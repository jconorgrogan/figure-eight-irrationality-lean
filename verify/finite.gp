read("core.gp");
\\ Certified bracket for 2L via ordinary Euler-Maclaurin on each progression.
scale=10^3700;
terms=1500;
shift0=12000;
berns=vector(terms,k,bernfrac(2*k));
tail(r)={
 my(a=3*shift0+r,w=scale\(3*a)+scale\(2*a^2),z=3*scale,d=a^3,u);
 for(k=1,terms,
  u=(numerator(berns[k])*z)\(denominator(berns[k])*d);
  w+=u;z*=9;d*=a^2
 );
 if(abs(u)>1,error("EM remainder"));
 w+sum(j=0,shift0-1,scale\((3*j+r)^2))
};
center=2*(tail(1)-tail(2));
lo=center-100000;hi=center+100000;

layer(v,p)={
 my(n=v[1],b=v[2],q=v[3],g=v[4],h=v[5],L=n+b+q,H=L+g+h,A=b+q+2*g,J=H-p+1,K=L-p);
 if(p==3,return(n*(2*logint(2*H+1,3)+2)+((H-b)^2\4)));
 if(p==2,return(n*(2*logint(H,p)+1)));
 if(p>H,return(0));
 if(p^2<=H,return(2*n*logint(H,p)));
 if(2*p<=H+1,return(2*n-max(0,min(p,min(A,K))-max(b,H+1-2*p)-q)));
 my(B=max(0,min(A,K)-b),R=max(0,K)+max(0,J-b)-B,S=B+max(0,min(b,J)-max(0,K)));
 min(2*n,min(n+R,2*R+S))
};
certsign(P)={
 my(G=P*denominator(P),a=0,b=0);
 forstep(j=poldegree(G),0,-1,
   a=min(a*lo,a*hi)\scale+scale*polcoef(G,j);
   b=max(b*lo,b*hi)\scale+scale*polcoef(G,j)+1;
 );
 if(a*b<=0,error("zero not excluded"));
 sign(a)
};
audit(v)={
 my(n=v[1],H=vecsum(v),M=pencil(v),A=M[1],B=M[2],P=interdet(A,B,n),T=content(P),np=0);
 if(!P || poldegree(P)>n-v[4] || subst(P,x,-1)!=matdet(A-B),error("interpolation"));
 forprime(p=2,500,
   my(t=valuation(T,p),e=layer(v,p),r=-1);
   if(p>=5 && p^2>H,
      r=matrank(Mod(p^2*A,p));
      if(t< -n-r,error("corank ",p));
   );
   if(t< -e,error("pole ",p));
   np++;print("prime,",n,",",v[2],",",v[3],",",v[4],",",v[5],",",p,",",t,",",e,",",r)
 );
 if(np!=95,error("primes"));
 print("row,",n,",",v[2],",",v[3],",",v[4],",",v[5],",",poldegree(P),",",valuation(T,2),",",valuation(T,3),",",certsign(P),",",np)
};
for(n=12,48,audit([n,round(n/5),max(1,round(n/20)),max(1,round(n/20)),round(n/10)]));
audit([28,5,1,2,3]);
for(j=2,4,audit([12*j,2*j,j,j,1]);audit([12*j,2*j,j,j,j]));
print("PASS finite");
