"""Exact integral of the finite part of the corank bound. All computations rational."""
from fractions import Fraction as F
from itertools import combinations
n,b,q,g,h=72,13,1,5,8
L=n+b+q; H=L+g+h; A=b+q+2*g
pos=lambda x:max(x,0)
def old(x):
 J=H-x;K=L-x
 B=pos(min(A,K)-b); R=pos(K)+pos(J-b)-B; S=B+pos(min(b,J)-pos(K))
 if x<=H/2:return 2*n-pos(min(x,K,A)-max(b,H-2*x)-q)
 return min(2*n,n+R,2*R+S)
# corank at theta=x, outside isolated breakpoints
def gains(x):
 k=[b,A,L,H,q,h]
 z=[u%x for u in k]
 t=sorted([0]+z[:4]+[x])
 s=sorted([z[5],(z[5]+x/2)%x,x/2])
 vals=[-sum(s[:3-i]) for i in range(4)]
 for y,Y in zip(t,t[1:]):
  B0,a,l,e=[u//x+(y<u%x) for u in k[:4]]
  d=2*e+1-a-2*l+B0-((h+x/2)//x)-h//x+q//x
  for i in range(4):vals[i]+=(Y-y)*pos(d-i)
 return [0,2*n-old(x),*vals]
def linear_integral(f,u,v,upper):
 # envelope of affine functions, intersections occur only at computed points
 w=(2*u+v)/3;z=(u+2*v)/3
 lines=[(2*a-b,2*b-a) for a,b in zip(f(w),f(z))]
 cuts={u,v}
 for (a,b),(c,d) in combinations(lines,2):
  if (a-c)*(b-d)<0:cuts.add(u+(v-u)*(a-c)/(a-c+d-b))
 cuts=sorted(cuts)
 def env(y):return (max if upper else min)(a+(b-a)*(y-u)/(v-u) for a,b in lines)
 return sum((env(i)+env(j))*(j-i)/2 for i,j in zip(cuts,cuts[1:]))
def integral(tail=F(1,2)):
 # below tail keep loss 2n. Above H/2 use three lines only.
 cuts={tail,F(H,2)}
 for a,c in combinations([0,b,A,L,H],2):
  for j in range(1,int((c-a)/tail)+1):cuts.add(F(c-a,j))
 for j in range(1,int(2*h/tail)+1):cuts.add(F(2*h,j))
 cuts.update(F(q,k) for k in range(1,int(q/tail)+1))
 cuts=sorted(x for x in cuts if tail<=x<=H/2)
 # extra breakpoints of old (4) for this design
 cuts=sorted(set(cuts)|{F(24),F(38),F(43),F(85,2)})
 # old gain: x in (38,43) => 2x-76, then 10 up to 49.5
 assert all(2*n-old(y)==min(10,pos(2*y-76)) for y in cuts)
 saving=sum(linear_integral(gains,u,v,True) for u,v in zip(cuts,cuts[1:]))
 def high(x):
  J=H-x;K=L-x
  B=pos(min(A,K)-b);R=pos(K)+pos(J-b)-B;S=B+pos(min(b,J)-pos(K))
  return [2*n,n+R,2*R+S]
 c=[F(H,2)]+list(map(F,range(50,H+1)))
 highloss=sum(linear_integral(high,i,j,False) for i,j in zip(c,c[1:]))
 baseline=n*H+highloss-90
 print('high',highloss,'baseline',baseline,'cuts',len(cuts),'saving inclusive',float(saving),'extra',float(saving-90))
 loss=n*H+highloss-saving
 print('loss rounded up to 0.000001',-((-loss*10**6)//1))
 return loss
if __name__=='__main__':integral()
