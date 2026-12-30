read("core.gp");
default(realprecision,380);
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
audit(v)={
 my(n=v[1],b=v[2],q=v[3],g=v[4],h=v[5],L=n+b+q,H=L+g+h,M=pencil(v),A=M[1],B=M[2],P=interdet(A,B,n),T=content(P),D=denominator(T));
 if(poldegree(P)>n-g || subst(P,x,-1)!=matdet(A-B),error("degree/interpolation"));
 my(z=2*imag(polylog(2,exp(2*I*Pi/3)))/sin(2*Pi/3),w=matdet(A+z*B),dec=-log(abs(w))/n^2,lc=log(D)/n^2,loss=0);
 print("START ",v," degree=",poldegree(P)," prec=",precision(w)," v2=",valuation(T,2)," v3=",valuation(T,3));
 if(precision(w)<160,error("precision"));
 print("p v(content) budget rank2 corank-budget");
 forprime(p=2,300,
   my(t=valuation(T,p),e=layer(v,p),r=-1,a=-1);
   if(p>=5 && p^2>H,
      r=matrank(Mod(p^2*A,p));a=n+r;
      if(t< -a,error("corank ",p));
   );
   if(t< -e,error("pole ",p));
   loss+=e*log(p);print(p," ",t," ",e," ",r," ",a)
 );
 print("DONE ",v," ",Strprintf("D=%.10f LCD=%.10f net=%.10f upper=%.10f",dec,lc,dec-lc,loss/n^2));
};
