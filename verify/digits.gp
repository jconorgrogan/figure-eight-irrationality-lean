read("core.gp");
read("modular.gp");
checkdigits(v,c=-1)={
 my(n=v[1],b=v[2],q=v[3],g=v[4],h=v[5],H=vecsum(v),L=n+b+q,M=pencil(v,0,c),A=M[3],P=M[4],D=M[5],U=build_Mtilde_table(H,L,c),B=U[1],Z=build_Z0_table(H,L),kap=if(c==-1,2/3,3/4));
 my(count=0,cen=0,pl=0);
 forprime(p=5,H,if(p*p>H,
  my(E=Mod(1,p)*(1-2*c/(2+c)*y-(2-c)/(2+c)*y^2)^((p-1)/2),ee=vector(p,i,polcoef(E,i-1,y)),eps=kronecker(if(c==-1,-3,-4),p));
  for(i=0,H,for(j=0,L-1,
   my(r=(j-i)%p,u=(i+r)\p,w=j\p,t=ee[r+1]);
   if(Mod(p^2*B[i+1,j+1],p)!=t*B[u+1,w+1],error("M ",[p,i,j]));
   if(Mod(p^2*Z[i+1,j+1],p)!=if(!r,Mod(Z[u+1,w+1],p),0),error("Z"));
   if(i>j && Mod(U[2][i-j],p)!=eps*t*if(u>w,U[2][u-w],0),error("beta"));
   count++;
  ));
  if(c==-1 && 2*p>H+1,
   my(J=H-p+1,K=L-p,Vs=matrix(n,J));
   for(l=0,J-1,
    my(z=2/3*(sum(i=p+l+1,H,ee[2*p+l-i+1]*P[,i+1])-Mod(D[,p+l+1],p)));
    Vs[,l+1]=z;
    if(l<L && Mod(p^2*A[,1+l],p)!=z,error("V ",[p,l]));
    if(l<K && l<=b+q+2*g && Mod(p^2*A[,p+1+l],p)!=-z,error("pair"));
    pl++;
   );
   for(j=max(J,b),min(p,L)-1,if(Mod(p*A[,1+j],p)!=-sum(l=0,J-1,Vs[,l+1]/(j-l)),error("central ",[v,p,j]));cen++);
  );
 ));
 print(v," c=",c," digits=",count," V=",pl," central=",cen)
};
frob(v,p,c=-1)={
 my(n=v[1],d=n-v[4],M=pencil(v,1,c),N=if(n>=20,modpencil(p*v,p),pencil(p*v,0,c)),eps=kronecker(if(c==-1,-3,-4),p));
 my(a=matrix(p,p),t=(2+c)*y,z=1+c*y+y^2);
 for(i=0,p-1,my(F=Mod(1,p)*sum(j=0,p-i-1,y^(i+2*j)));for(l=0,p-1,
 a[l+1,i+1]=polcoef(F,l,y)/(2+c)^l;F-=a[l+1,i+1]*t^l*z^(p-1-l));if(F,error("basis")));
 for(i=0,p-1,for(l=0,p-1,for(k=1,2,
  my(X=matrix(n,n,j,r,N[k][p*(j-1)+i+1,p*(r-1)+l+1]));
  my(Y=a[l+1,i+1]*M[k][1..n,]+if(i,a[l+1,p-i+1]*M[k][2..n+1,],0));
  if(Mod(if(k==1,if(n>=20,1,p^2),eps)*X,p)!=Y,error("frob ",[p,i,l,k]));
 )));
 print("whole pencil OK ",v," p=",p," c=",c," dim=",n*p)
};
for(j=1,4,checkdigits([12*j,2*j,j,j,1]);checkdigits([12*j,2*j,j,j,j]));
checkdigits([20,4,1,1,2]);checkdigits([40,8,2,2,4]);checkdigits([12,2,1,1,1],0);
frob([3,1,1,1,1],11);frob([3,1,1,1,1],13);frob([3,1,1,1,1],11,0);
frob([12,2,1,1,1],19);
frob([20,4,1,1,2],29);
checkdigits([28,5,1,2,3]);
