default(realprecision, 100);
cl2(t) = imag(polylog(2, exp(I*t)));

build_Mtilde_table(Imax, Jmax, cmod) = {
  my(M = max(Imax, Jmax) + 2, a = 2 - cmod, lam = cmod/(2+cmod), nu = (2-cmod)/(2+cmod));
  my(U = vector(M+2)); U[1] = 1; U[2] = cmod;
  for(m=3, M+2, U[m] = cmod*U[m-1] - U[m-2]);
  my(lg = vector(M+2), v = 0);
  for(m=1, M+2, lg[m] = (2*v + U[m]/m)/m; v += U[m]/m);
  my(beta = vector(Imax+2), mu = vector(Imax+2), b0 = vector(Imax+2));
  my(P = 1, step = y^2 - cmod*y + 1, apow = 1);
  for(i=0, Imax+1,
    beta[i+1] = polcoef(P, i, y) / apow;
    my(smu = 0, sb0 = 0);
    for(m=1, i, my(cm = polcoef(P, i + m, y)); smu += cm * U[m] / m; sb0 += cm * lg[m]);
    mu[i+1] = 2 * smu / apow; b0[i+1] = 2 * sb0 / apow;
    P *= step; apow *= a;
  );
  my(gam = vector(Jmax+2), k0 = vector(Jmax+2));
  gam[1] = 1; k0[1] = 0;
  if(Jmax >= 1, gam[2] = lam; k0[2] = 2 / (2 + cmod));
  for(j=2, Jmax+1,
    gam[j+1] = ((2*j-1)*lam*gam[j] + (j-1)*nu*gam[j-1]) / j;
    k0[j+1]  = ((2*j-1)*lam*k0[j]  + (j-1)*nu*k0[j-1] + 2/(j*(2+cmod))) / j;
  );
  my(M0 = matrix(Imax+1, Jmax+1));
  for(j=0, Jmax, M0[1, j+1] = k0[j+1]);
  for(i=1, Imax, M0[i+1, 1] = b0[i]);
  for(i=1, Imax, for(j=1, Jmax, M0[i+1, j+1] = M0[i, j] - mu[i] / j));
  return([M0, beta, gam]);
};

build_Z0_table(Imax, Jmax) = {
  my(M = max(Imax, Jmax) + 1, B1 = vector(M+1), B2 = vector(M+1));
  for(i=1, M, B1[i+1] = B1[i] + 1/i; B2[i+1] = B2[i] + 1/i^2);
  matrix(Imax+1, Jmax+1, i, j, if(i == j, -B2[i], (B1[i] - B1[j]) / (i - j)));
};

build_PD(n, b, q, g, h, cmod,extra=0) = {
  my(L = n + b + q, C = L + g, dmax = max(g, n - 1 - g+extra));
  my(S = vector(dmax + 1), V = vector(dmax + 1), u = (2 + cmod) - cmod*y);
  S[1] = 2; V[1] = 0;
  if(dmax >= 1, S[2] = u; V[2] = 1);
  for(d=2, dmax,
    S[d+1] = u * S[d] - y^2 * S[d-1];
    V[d+1] = u * V[d] - y^2 * V[d-1];
  );
  my(Ps = vector(n+extra), Ds = vector(n+extra), fac = (1 - y)^h);
  for(r=0, n-1+extra,
    my(d = abs(r - g), sgn = if(r > g, 1, if(r < g, -1, 0)));
    Ps[r+1] = fac * y^(C - d) * S[d+1] / 2;
    Ds[r+1] = if(d == 0, 0, sgn * ((2 + cmod)/2) * fac * y^(C - d) * V[d+1]);
  );
  return([Ps, Ds]);
};

pencil(v,extra=0,c=-1)={
  my(n=v[1],b=v[2],q=v[3],g=v[4],h=v[5],L=n+b+q,H=L+g+h,kap=if(c==-1,2/3,3/4));
  my(T=build_Mtilde_table(H,L,c),R=build_PD(n,b,q,g,h,c,extra),Z=build_Z0_table(H,L));
  my(P=matrix(n+extra,H+1,i,j,polcoef(R[1][i],j-1,y)),D=matrix(n+extra,H+1,i,j,polcoef(R[2][i],j-1,y)),W=matrix(H+1,L+1,i,j,if(i>j,T[2][i-j])));
  my(F=matrix(L+1,n,i,j,if(0<=i-j-b && i-j-b<=q,(-1)^(i-j-b)*binomial(q,i-j-b))));
  my(A=P*T[1]-kap*D*Z);
  if(P*matrix(H+1,L,i,j,if(j>=i,T[3][j-i+1]))!=D[,1..L],error("contact"));
  [A*F,P*W*F,A,P,D]
};
baseforms(v,c=-1)={
  my(M=pencil(v,1,c),n=v[1],B=M[1]+x*M[2]);
  vector(3,i,interdet(M[1][1..n,]+[0,1,-1][i]*M[1][2..n+1,],M[2][1..n,]+[0,1,-1][i]*M[2][2..n+1,],n))
};
witness(v,c=-1)={
  my(F=baseforms(v,c),n=v[1],d=n-v[4],H=vecsum(v),G=prod(i=1,3,F[i]));
  if(poldegree(G)!=3*d,print("degrees ",vector(3,i,poldegree(F[i])));return(0));
  forprime(p=H+1,10000,my(U=Mod(1,p)*G);
    if(poldegree(U)==3*d && poldegree(gcd(U,deriv(U)))==0 && poldegree(gcd(U,lift(Mod(x,U)^p)-x))==0,
    print(v," witness=",p," degrees=",d," lc=",vector(3,i,lift(Mod(pollead(F[i]),p)))," polys=",vector(3,i,lift(F[i]*Mod(1,p))));return(p)));
  print("failed ",v);0
};
interdet(A,B,d)={
  my(f=1,P=0,D=lcm(denominator(A),denominator(B)),U=D*A,V=D*B);
  for(k=0,d,P+=f*(matdet(U+k*V)-subst(P,x,k))/k!;f*=x-k);
  P/D^matsize(A)[1]
};
