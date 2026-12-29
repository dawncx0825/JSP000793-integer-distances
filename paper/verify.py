"""Check the base 8 / 4 construction. Integers only. All pairs for tiny n, every digit layer through n=128."""
from itertools import combinations
def setup(n):
 h=(n-1).bit_length()
 return 8**n,h,4**h
def column(n,i,a):
 B,h,K=setup(n)
 H=0;Y=i*2**n*2**h
 for r in range(n):
  b=i//8**r%8
  c=(a*4**(n-h))//4**r%4
  H+=1000*(b+8*c)*64**r
  Y+=b*8**r*(2**(r+h)+2**n*(r+1))
 return H,a,Y
for n in range(1,4):
 B,h,K=setup(n)
 den=10**8*K*2**(n+h)
 points=[]
 for i in range(B):
  for a in range(K):
   H,_,Y=column(n,i,a)
   x=H*den+10*a*2**(n+h); y=Y*10**8*K
   w=2**(n+h);b=den//4
   assert (x+w)**2+(y+b)**2<(1000*B*B*den)**2
   points.append((x,y,H))
 count=0
 for (x,y,H),(u,v,G) in combinations(points,2):
  d=abs(H-G)*den
  assert d>0
  assert (abs(x-u)-2*w)**2+max(0,abs(y-v)-2*b)**2>=(d+8*w)**2
  assert (abs(x-u)+2*w)**2+(abs(y-v)+2*b)**2<(d+den*64//100)**2
  count+=1
 print(n,B,K,count,'all rectangle pairs passed',flush=True)
from fractions import Fraction as F
c=0
for n in range(1,129):
 B,h,K=setup(n)
 assert n*n<=K<4*n*n and h<=n
 prev=0
 for k in range(n):
  q=F(2**k,2**n)+F(k+1,2**h)
  assert q-prev>=F(2**k,2**(n+1))+F(1,2**h)
  assert q<=2
  prev=q
  u,v=F(4**k,4**n),F(1,K)
  lo=1000*(64**k-31*(64**k-1)//63)
  hi=31000*((64**(k+1)-1)//63)
  assert 500*64**k<lo<=hi<32000*64**k
  e=F(4,10**7)*u+F(2,10**8)*v
  assert e+F(625*64**k,2)/(lo-e)<F(64,100)
  assert (F(1,4)*u+v)*64**k-2*hi*e>=(F(22,100)*u+F(99,100)*v)*64**k
  assert F(99,100)*v>=65000*8*F(1,10**8)*v
  c+=1
print(c,'layer envelopes passed')
