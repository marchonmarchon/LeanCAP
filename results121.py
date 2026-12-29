"""Versioned verification results. Human and Lean output stays on stderr in JSON mode."""
import os,sys,json,contextlib

@contextlib.contextmanager
def report(enabled,command):
    if not enabled:
        yield {}
        return
    sys.stdout.flush()
    saved=os.dup(1)
    status=dict(schema='leancap.verification/1',command=command,verified=False,
                model_bound=False,model_sha256=None,certificate_sha256=None,
                local_folds=None,branch_verified=False,endpoint_coverage='unknown',
                traversal_complete=None,count_scope=None,exact_count=None,
                fold_completeness='unknown')
    try:
        os.dup2(2,1)
        yield status
    except BaseException as e:
        status.update(verified=False,error=str(e),local_folds=None,branch_verified=False,
                      exact_count=None,count_scope=None,fold_completeness='unknown')
        raise
    finally:
        sys.stdout.flush()
        os.dup2(saved,1)
        os.close(saved)
        print(json.dumps(status,sort_keys=True,allow_nan=False),flush=True)
