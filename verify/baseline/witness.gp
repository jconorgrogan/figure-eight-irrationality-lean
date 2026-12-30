read("core.gp");
verify(v,p,cycles)={
 my(M=pencil(v,1),F=baseforms(v),n=v[1],d=n-v[4],G=1);
 for(i=1,3,
   my(s=[0,1,-1][i],T=lift(Mod(1,p)*F[i]),Z=M[1]-M[2]);
   if(poldegree(F[i])!=d || poldegree(T)!=d,error("degree"));
   if(subst(F[i],x,-1)!=matdet(Z[1..n,]+s*Z[2..n+1,]),error("interpolation"));
   for(j=1,v[4],if(s && M[2][2*v[4]+1-j,]+s*M[2][2*v[4]+2-j,]!=s*(M[2][j,]+s*M[2][j+1,]),error("symmetry")));
   G*=Mod(1,p)*T;
   print(p," ",s," ",Vecrev(T));
 );
 if(poldegree(gcd(G,deriv(G))) || poldegree(gcd(G,lift(Mod(x,G)^p)-x)),error("gcd"));
 my(A=factor(G)[,1],ct=vecsort(vector(#A,j,poldegree(A[j]))));
 if(ct!=cycles,error("cycle type"));
 print("PASS witness ",p," squarefree, no roots, cycles ",ct)
};
verify([28,5,1,2,3],83,[2,2,2,4,5,7,10,22,24]);
verify([20,4,1,1,2],53,[2,2,3,3,4,5,6,6,9,17]);
