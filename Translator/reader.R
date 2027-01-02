# Native syntax inspection only. Source never enters eval or source().
scalar <- function(x) {
 if (is.numeric(x) && is.finite(x) && abs(x)<2^52 && x==floor(x)) return(paste0("c",sprintf("%.0f",x)))
 stopifnot(is.call(x),is.symbol(x[[1]]))
 op=as.character(x[[1]])
 if(op=="[" && length(x)==3 && identical(x[[2]],quote(state)) && is.numeric(x[[3]]) && x[[3]]==floor(x[[3]])) return(paste0("x",x[[3]]))
 if(op=="(" && length(x)==2) return(scalar(x[[2]]))
 stopifnot(op %in% c("+","-","*","/","^"))
 a=scalar(x[[2]])
 neg=function(v) if(startsWith(v,"c")) scalar(-as.numeric(substring(v,2))) else paste("*",v,"c-1")
 if(length(x)==2 && op %in% c("+","-")) return(if(op=="+") a else neg(a))
 stopifnot(length(x)==3)
 b=scalar(x[[3]])
 if(op=="-")return(paste("+",a,neg(b)))
 paste(op,a,b)
}
p=parse(text=readLines(file("stdin"),warn=FALSE),keep.source=FALSE)
stopifnot(length(p)==1)
f=p[[1]]
if(is.call(f) && as.character(f[[1]]) %in% c("<-","=")){
 stopifnot(is.call(f[[3]]),identical(f[[3]][[1]],quote(`function`)),length(f[[3]][[2]]) %in% 2:3 && identical(names(f[[3]][[2]]),head(c("t","state","p"),length(f[[3]][[2]]))))
 f=f[[3]][[3]]
 stopifnot(identical(f[[1]],quote(`{`)),length(f)==2)
 f=f[[2]]
}
stopifnot(identical(f[[1]],quote(list)),length(f)==2,identical(f[[2]][[1]],quote(c)))
cat(paste(vapply(as.list(f[[2]])[-1],scalar,""),collapse=";"))
