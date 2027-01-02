# Input lines are hex encoded source bytes. Never evaluate source.
clean(e) = filter(x->!(x isa LineNumberNode),e.args)
function scalar(e)
    e isa Float64 && isinteger(e) && abs(e)<2^52 && return "c$(Int(e))"
    e isa Int && return "c$e"
    e isa Expr || error("non-integer or name")
    if e.head == :ref && length(e.args)==2 && e.args[1] === :u && e.args[2] isa Int
        return "x$(e.args[2])"
    end
    e.head == :call || error("expression")
    op,a...=e.args
    op in (:+,:-,:*,:/,:^) || error("operator")
    v=map(scalar,a)
    if length(v)==1 && op in (:+,:-)
        op==:+ && return v[1]
        return "* $(v[1]) c-1"
    end
    length(v)==2 || (length(v)>2 && op in (:+,:*)) || error("arity")
    if op==:-
        b=a[2] isa Int ? "c$(-big(a[2]))" : "* $(v[2]) c-1"
        return "+ $(v[1]) $b"
    end
    foldl((x,y)->"$op $x $y",v)
end
function parsefield(src)
    body=clean(Meta.parseall(src))
    if length(body)==1 && Meta.isexpr(body[1],:function,2)
        sig,block=body[1].args
        Meta.isexpr(sig,:call,5) && sig.args[1] isa Symbol && sig.args[2:end]==[:du,:u,:p,:t] || error("signature")
        Meta.isexpr(block,:block) || error("body")
        body=clean(block)
        !isempty(body) && body[end]===:nothing && pop!(body)
    end
    1<=length(body)<=10 || error("size")
    rows=String[]
    for (i,e) in enumerate(body)
        Meta.isexpr(e,:(=),2) || error("statement")
        lhs,rhs=e.args
        Meta.isexpr(lhs,:ref,2) && lhs.args[1]===:du && lhs.args[2]===i || error("output")
        push!(rows,scalar(rhs))
    end
    join(rows,";")
end
for s in eachline()
    try
        println(parsefield(String(hex2bytes(s))))
    catch err
        println("BLOCK")
    end
end
