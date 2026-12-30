read("core.gp");
default(realprecision,240);
quad(c,i,j)={
  my(a=2-c,al=acos(c/2.),r=if(c==-1,2/3,1/2));
  my(f(t)=my(z=(2*cos(t)-c)/a);if(abs(z)<1/10,sum(k=0,202,z^(i+k)/(j+1+k)),z^(i-j-1)*(log(a/(4*sin(t/2)^2))-sum(k=1,j,z^k/k))));
  ((1-r)*intnum(t=0,al,f(t))-r*intnum(t=al,Pi,f(t)))/sin(al)
};
period(c)={
 my(al=acos(c/2.),target=if(c==-1,lfun(-3,2),Catalan),M=build_Mtilde_table(6,6,c),kap=if(c==-1,2/3,3/4),err=0);
 print("Clausen error ",abs(target-cl2(al)/sin(al)));
 for(i=0,4,for(j=0,4,
   my(q=quad(c,i,j),z=M[1][i+1,j+1]+if(i>j,2*target*M[2][i-j],kap*zeta(2)*M[3][j-i+1]));
   err=max(err,abs(q-z));
 ));
 print("c=",c," 25 entries worst error ",err);
 if(err>1.e-160,error("quadrature"))
};
period(-1);period(0);
