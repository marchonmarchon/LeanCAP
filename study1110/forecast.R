# Paired bootstrap predictions on a single estimated model.
options(warn=1)
library(zoo)
library(xts)
library(matrixcalc)
library(foreach)
library(doSNOW)
library(ks)
library(quantmod)
vech <- matrixcalc::vech
# Column naming only. Avoid the unrelated lessR graphics dependencies.
to <- function(prefix,n,same.size) paste0(prefix,seq_len(n))
for (file in c('rcov','misc','startingVLSTAR','VLSTAR','predict.VLSTAR'))
    source(paste0('starvars/R/',file,'.R'),local=.GlobalEnv)
load('starvars/data/techprices.RData')
set.seed(261088)
techchol <- rcov(techprices,freq='monthly',make.ret=TRUE,cholesky=TRUE)[['Cholesky Factors']]
st <- lag(techchol,1)[-1,]
cat('DATA',dim(techchol),'\n')
init <- startingVLSTAR(techchol[-1,],p=1,m=2,st=st[,5],n.combi=20,singlecgamma=FALSE,ncores=4)
fit <- VLSTAR(techchol[-1,],p=1,m=2,st=st[,5],starting=init,method='NLS',n.iter=30,ncores=4)
pred <- function(idx,seed,B=1000){
    set.seed(seed)
    z <- predict.VLSTAR(fit,n.ahead=2,st.num=idx,method='bootstrap',B=B)
    sapply(z$forecasts,function(x)x[,1])
}
paper <- c(8.370493,3.131276,3.508982,5.188099,1.794161,3.381696)
for(seed in c(261088,111,312,2001,51)){
    x <- pred(5,seed)
    y <- pred(3,seed)
    stopifnot(all(is.finite(x)),all(is.finite(y)),identical(x[1,],y[1,]),identical(x,pred(5,seed)))
    # Independent vectorized reconstruction, columns sampled in package order.
    set.seed(seed)
    residual <- fit$residuals
    err <- sapply(seq_len(6),function(j) vapply(seq_len(1000),function(i)sample(residual[,j],1),numeric(1)))
    z <- c(1,x[1,])
    zavg <- z+c(0,colMeans(err))
    b <- fit$B
    linear <- drop(z %*% b[,1:6])
    base <- drop(zavg %*% b[,1:6])
    nonlin <- drop(zavg %*% b[,7:12])
    calc <- function(i) linear+base+nonlin*plogis(fit$Gammac[,1]*(x[1,i]-fit$Gammac[,2]))
    e <- max(abs(c(x[2,]-calc(5),y[2,]-calc(3))))
    cat('RESAMPLED_LINEAR',seed,sprintf('%.12g',base),'\n')
    cat('CHECK',e,'BASELINE',sprintf('%.10g',linear),'\n')
    stopifnot(e<1e-5)
    for(i in 1:6) cat('PAIR',seed,i,sprintf('%.12g',c(x[1,i],x[2,i],y[2,i],y[2,i]-x[2,i])),'\n')
    cat('FIRST_STEP_LINF',max(abs(x[1,]-paper)),'\n')
}
print(sessionInfo())
