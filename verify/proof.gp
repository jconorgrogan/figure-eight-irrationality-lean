read("auditlib.gp");
gain(v,p)={
 my(n=v[1],b=v[2],q=v[3],g=v[4],h=v[5],L=n+b+q,A=b+q+2*g,H=L+g+h,r=(p-1)/2);
 my(s=vecsort([(h+r)%p,h%p,r]),T=(h+r)\p+h\p-q\p);
 my(d=vector(p,i, 2*((H+p-i)\p)+1-((A+1+p-i)\p)-2*((L+p-i)\p)+((b+p-i)\p)-T));
 max(0,vecmax(vector(4,j,sum(i=1,p,max(d[i]-j+1,0))-sum(i=1,4-j,s[i]))))
};
test(v,full)={
 my(n=v[1],b=v[2],q=v[3],g=v[4],h=v[5],d=n-g,H=vecsum(v),M=pencil(v,1),A=M[1][1..n,],B=M[2][1..n,],P=interdet(A,B,n),c=content(P),cnt=0);
 if(poldegree(P)!=d || subst(P,x,-1)!=matdet(A-B),error("interpolation"));
 print("Design ",v," degree ",d," H ",H," v3 ",valuation(c,3)," quadratic ",(H-b)^2/4," finite budget ",layer(v,3));
 print("p valuation old new rank gain");
 forprime(p=2,500,
  my(e=layer(v,p),f=e,r=-1,a=0,t=valuation(c,p));cnt++;
  if(p>=5 && p^2>H && 2*p<=H+1,
   r=matrank(Mod(p^2*A,p));a=gain(v,p);f=min(f,2*n-a);
   if(n-r<a,error("gain ",p))
  );
  if(t< -f,error("pole ",p));
  print(p," ",t," ",e," ",f," ",r," ",a)
 );
 if(cnt!=95,error("prime count"));
 my(D=denominator(c));forprime(p=2,H,D/=p^valuation(D,p));if(D!=1,error("large factor"));
 print("PASS 95 primes, 0 violations, no denominator primes above H");
 if(!full,return(1));
 my(F=[P,0,0]);
 for(i=2,3,my(s=5-2*i,U=A+s*M[1][2..n+1,],V=B+s*M[2][2..n+1,]);F[i]=interdet(U,V,n);if(subst(F[i],x,-1)!=matdet(U-V),error("det")));
 print("degrees over Q ",vector(3,i,poldegree(F[i])));
 if(vector(3,i,poldegree(F[i]))!=[d,d,d],error("degree"));
 forprime(p=H+1,10000,
  my(R=Mod(1,p)*F,G=prod(i=1,3,R[i]));
  if(poldegree(G)!=3*d,next);
  my(g1=gcd(G,deriv(G)),g2=gcd(G,lift(Mod(x,G)^p)-x));
  if(poldegree(g1)!=0||poldegree(g2)!=0,next);
  my(roots=sum(i=0,p-1,subst(G,x,i)==0));if(roots,error("root"));
  print("WITNESS ",p," degrees ",vector(3,i,poldegree(R[i]))," leading ",vector(3,i,lift(pollead(R[i])))," constants ",vector(3,i,lift(polcoef(R[i],0))));
  print("monic gcds ",lift(g1/pollead(g1))," ",lift(g2/pollead(g2))," roots ",roots);
  print("cycles ",vector(matsize(factor(G))[1],i,poldegree(factor(G)[i,1])));
  print("reductions ",lift(R));return(p)
 );error("witness missing")
};
test([28,5,1,2,3],0)
test([48,9,2,3,5],0)
test([56,10,2,4,6],0)
test([72,13,1,5,8],1)
print("ARITHMETIC COMPLETE")
