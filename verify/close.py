"""Rational closing inequalities. No third-party dependencies."""
from pole import integral
from fractions import Fraction as F
from decimal import Decimal as D
import sys
s=open(sys.argv[1]).read().splitlines()
assert s[:2]==['real mass 89940000 paired mass 10060000 E_lower -115262183','A -119903000 B -268602000 C 91900000 D 273242817 rho 480405000']
assert [x.split()[:2] for x in s[2:6]]==[['passed',i] for i in ('polygon','0','1','2')]
assert s[6].startswith('ZERO overflows.')
loss=integral()
base=F('9635.719281')
assert loss<base
u=F(1,2)
logupper=2*sum(u**k/k for k in range(1,44,2))+2*u**45/45/(1-u*u)
L=base+1849*logupper
a,b,c,e=[F(i,10**8) for i in (-119903000,-268602000,91900000,-115262183)]
decay=(e-a-b)*72**2
rho=(c-a-b)*72
eta=decay-L
mu=67*rho/eta
assert eta>0 and mu<F('9.277859')
print('D',float(decay),'rho',float(rho),'Lambda upper',float(L),'eta lower',float(eta))
print('Ratio upper (printed in decimal approximation)',D(mu.numerator)/D(mu.denominator))
print('PASS mu < 9.277859')
