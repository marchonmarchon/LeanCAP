"""Strict command options. Parse all flags before reading any files."""
from pathlib import Path
import json
import sys
from . import verify_model, worksheet, compare_model, bind_parameters, inspect_source
from .evidence import unique

FLAGS = {
    'inspect': set(),
    'verify': set(),
    'worksheet': {'--context', '--parameters'},
    'review': {'--context', '--parameters', '--dynamics', '--target'},
}

def parse(args):
    if not args or args[0] not in FLAGS:
        raise ValueError('Use inspect, verify, worksheet or review')
    op = args[0]
    positional, opts = [], {}
    tokens = iter(args[1:])
    for token in tokens:
        if not token.startswith('--'):
            positional.append(token)
            continue
        if token not in FLAGS[op]:
            raise ValueError('Unsupported option '+token)
        if token in opts:
            raise ValueError('Repeated option '+token)
        value = next(tokens, None)
        if not value or value.startswith('--'):
            raise ValueError('Missing value for '+token)
        opts[token] = value
    return op, positional, opts

def read_object(path, option):
    obj = json.loads(Path(path).read_bytes(), object_pairs_hook=unique)
    if type(obj) is not dict:
        raise ValueError(option+' requires a JSON object')
    return obj

def main(args):
    op, pos, opts = parse(args)
    if op == 'inspect':
        lang, path = pos
        return inspect_source(Path(path).read_bytes(),lang)
    if op == 'verify':
        model, label, dest = pos
        return verify_model(Path(model).read_bytes(),label,dest)
    context = read_object(opts['--context'],'--context') if '--context' in opts else None
    if '--parameters' in opts:
        context = bind_parameters(context,Path(opts['--parameters']).read_bytes())
    if op == 'review':
        model, label, *pos = pos
        if not pos and opts.keys() - {'--dynamics'}:
            raise ValueError('Source options require a source worksheet')
    sheet = None
    if pos or op == 'worksheet':
        lang, path, *states = pos
        sheet = worksheet(Path(path).read_bytes(),lang,states,context=context)
    if op == 'worksheet':
        return sheet
    target = read_object(opts['--target'],'--target') if '--target' in opts else None
    return compare_model(sheet, Path(model).read_bytes(),label,
                         dynamics=opts.get('--dynamics','unknown'),target=target)

if __name__ == '__main__':
    try:
        print(json.dumps(main(sys.argv[1:]),indent=2))
    except Exception as exc:
        print('No verdict.',exc,file=sys.stderr)
        sys.exit(1)
