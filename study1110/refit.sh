#!/usr/bin/env bash
# Intended for a fresh Ubuntu 24.04 CI runner. Installs distribution packages.
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 TZ=UTC
[ ! -e starvars ] && [ ! -L starvars ] || exit 1
sudo apt-get update -qq
sudo apt-get install -y --no-install-recommends r-base-core r-cran-xts r-cran-quantmod r-cran-ks r-cran-matrixcalc r-cran-dosnow r-cran-mass r-cran-optimparallel
git init -q starvars
for rev in 6baf13ef5e9388f56a7d28737db0df8713bab90e 49525dfc591c72162cac2cbc59abf30d05608450; do
  git -C starvars fetch --depth=1 https://github.com/cran/starvars.git "$rev"
  git -C starvars checkout -q FETCH_HEAD
  echo "REV $rev"
  Rscript --vanilla study1110/limit.R
  Rscript --vanilla study1110/forecast.R
done