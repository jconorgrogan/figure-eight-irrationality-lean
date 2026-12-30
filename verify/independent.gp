\\ Independent witness over F_257. No imported routines or precomputed coefficients.
{
 my(p=257,n=72,g=5,h=8,b=13,q=1,L=86,C=91,H=99,one=Mod(1,p));
 if(!isprime(p),error("not prime"));
 my(f=(1+one*(2*t-3*t^2)+O(t^(H+3)))^(-1/2));
 my(K=2*f*intformal(-log(1-one*t+O(t^(H+3)))*f/t,t));
 my(mu=vector(H+1),beta=vector(H+1),U=vector(H+1),A=matrix(H+1,L),D=matrix(H+1,L));
 my(H1=vector(H+1),H2=vector(H+1),z=one);
 for(i=1,H,H1[i+1]=H1[i]+one/i;H2[i+1]=H2[i]+one/i^2);
 for(i=0,H,
  my(v=0);beta[i+1]=polcoef(z,i,y);
  for(m=1,i,
   my(r=kronecker(-3,m)*one/m,a=2*polcoef(z,i+m,y));
   mu[i+1]+=a*r;U[i+1]+=a*(2*v+r)/m;v+=r
  );
  z*=one*(1+y+y^2)/3
 );
 for(i=0,H,for(j=0,L-1,
  A[i+1,j+1]=if(i==0,polcoef(K,j,t),if(j==0,U[i],A[i,j]-mu[i]/j));
  D[i+1,j+1]=if(i==j,-H2[i+1],(H1[i+1]-H1[j+1])/(i-j))
 ));
 my(W=matrix(H+1,L,i,j,if(i>j,beta[i-j])));
 my(P=matrix(n+1,H+1),Q=P);
 \\ Power sums for the two roots of X^2-(1+t)X+t^2 = 0.
 for(r=0,n,
   my(d=abs(r-g),a=2*one,u=one*(1+t),v=0,w=one);
   for(k=1,d,my(m=u,l=w);u=(1+t)*u-t^2*a;w=(1+t)*w-t^2*v;a=m;v=l);
   my(Z=one*t^(C-d)*(1-t)^h/2);
   for(i=0,H,P[r+1,i+1]=polcoef(Z*a,i,t);Q[r+1,i+1]=sign(r-g)*polcoef(Z*v,i,t))
 );
 my(R=P*A-2*one/3*Q*D,S=P*W);
 my(M=R[,b+1..L-1]-R[,b+2..L],B=S[,b+1..L-1]-S[,b+2..L]);
 my(G=one);
 for(k=1,3,
  my(s=[0,1,-1][k],M0=M[1..n,]+s*M[2..n+1,],M1=B[1..n,]+s*B[2..n+1,]);
  my(xs=vector(p,i,one*(i-1)),ys=vector(p,i,matdet(M0+xs[i]*M1)));
  my(F=polinterpolate(xs[1..n+1],ys[1..n+1]));
  if(poldegree(F)!=67 || lift(pollead(F))!=[58,195,126][k],error("degree/leading"));
  for(i=1,p,if(ys[i]==0||subst(F,x,xs[i])!=ys[i],error("root or interpolation discrepancy")));
  print("sigma ",s," degree ",poldegree(F)," leading ",lift(pollead(F))," constant ",lift(ys[1])," roots 0 interpolated evaluations checked 257");
  G*=F
 );
 my(a=gcd(G,deriv(G)),b1=gcd(G,x^p-x));
 if(poldegree(G)!=201||poldegree(a)||poldegree(b1),error("gcd"));
 print("PASS independent 257 product degree 201 normalized gcds ",lift(a/pollead(a))," ",lift(b1/pollead(b1)))
}
