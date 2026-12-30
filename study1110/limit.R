# Synthetic linear limit. No refitting or historical data needed.
source('starvars/R/predict.VLSTAR.R')
test <- function(n, samples){
  r <- 2*n+10
  state <- matrix(0,r,n)
  design <- cbind(1,state)
  B <- matrix(0,n+1,2*n)
  B[1,1:n] <- seq_len(n)
  mock <- list(Data=list(state,design), p=1, constant=TRUE, exo=NULL,
               Gtilde=list(rbind(diag(n),diag(n)/2)), B=B,
               Bhat=matrix(0,1,n,dimnames=list(NULL,paste0("y",seq_len(n)))),
               residuals=matrix(0,r,n), Omega=diag(n), st=rep(0,r),
               Gammac=cbind(rep(1,n),rep(0,n)))
  set.seed(19)
  ans <- predict.VLSTAR(mock,n.ahead=2,st.num=1,method="bootstrap",B=samples)
  y <- unname(sapply(ans$forecasts,function(x)x[,1]))
  stopifnot(all(y[1,]==seq_len(n)),all(y[2,]==2*seq_len(n)))
  cat('CONTROL',n,samples,paste(y[1,],collapse=','),paste(y[2,],collapse=','),'\n')
}
for(n in c(3,4,6))for(B in c(2,31,1000))test(n,B)
