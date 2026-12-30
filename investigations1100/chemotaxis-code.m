% Normalized excerpt for the specified reduction. https://github.com/mileknz/RD_chemotaxis/blob/f42990fb637aff545ce4479abe07225b78cc620b/Fig9_eigenvalues.m#L12-L14 archived matrix times perturbation
e = 0.05
v = 0.8
w = 12.5
q = 1
chi = 0
dx = -q*x+chi*q*y
dy = 440*x+(-q+2200*(-1+2*v*w))*y+2200*v.^2*e*z
dz = 440*x-2*2200*v*w*y+(-q+2200*(-v^2)*e)*z
