\\ Direct modular build of p^2 A and B from separate moment boundaries
modpencil(v,p)={
 my(n=v[1],b=v[2],q=v[3],g=v[4],h=v[5],H=vecsum(v),L=n+b+q);
 my(U=vector(H+1,i,kronecker(-3,i)),lg=vector(H+1),acc=0);
 for(i=1,H,lg[i]=Mod(p^2*(2*acc+U[i]/i)/i,p);acc+=U[i]/i);
 my(mu=vector(H+1),B=vector(H+1),beta=vector(H+1),R=Mod(1,p));
 my(V=vector(H+1,i,Mod(p*U[i]/i,p)));
 for(i=0,H,
  beta[i+1]=polcoef(R,i,y);
  mu[i+1]=2*sum(m=1,i,polcoef(R,i+m,y)*V[m]);
  B[i+1]=2*sum(m=1,i,polcoef(R,i+m,y)*lg[m]);
  R*= (y^2+y+1)/3
 );
 my(K=vector(L+1));K[2]=2;
 for(j=2,L,K[j+1]=(-(2*j-1)*K[j]+3*(j-1)*K[j-1]+2/j)/j);
 my(M=matrix(H+1,L),Z=matrix(H+1,L),W=matrix(H+1,L,i,j,if(i>j,beta[i-j],0)));
 for(i=1,H,M[i+1,1]=B[i]);
 for(j=0,L-1,M[1,j+1]=Mod(p^2*K[j+1],p));
 for(i=1,H,for(j=1,L-1,M[i+1,j+1]=M[i,j]-mu[i]*Mod(p/j,p)));
 my(h1=vector(H+1),h2=vector(H+1));
 for(i=1,H,h1[i+1]=h1[i]+Mod(p/i,p);h2[i+1]=h2[i]+Mod(p^2/i^2,p));
 Z=matrix(H+1,L,i,j,if(i==j,-h2[i],(h1[i]-h1[j])*Mod(p/(i-j),p)));
 my(pd=build_PD(n,b,q,g,h,-1),P=Mod(1,p)*matrix(n,H+1,i,j,polcoef(pd[1][i],j-1,y)),D=Mod(1,p)*matrix(n,H+1,i,j,polcoef(pd[2][i],j-1,y)));
 my(F=matrix(L,n,i,j,if(0<=i-j-b && i-j-b<=q,(-1)^(i-j-b)*binomial(q,i-j-b))));
 [(P*M-2/3*D*Z)*F,P*W*F]
};
