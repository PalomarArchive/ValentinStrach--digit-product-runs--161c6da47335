from math import prod
from pathlib import Path
assert __debug__
def P(x):
    return prod(map(int,str(x)))
def v(n,p):
    assert n>0
    a=0
    while n%p==0:
        a+=1
        n//=p
    return a
n=355555557718363769724543983115779999999
p=1594922521797752112000000000
for i in range(7):
    q=P(n+i*p)
    print(i,n+i*p,q)
    assert q==(p if i<6 else 0)
assert not any(P(b)>0 and all(P(b+i*s)==P(b) for i in range(1,6))
    for b in range(1,100) for s in range(1,10) if b+5*s<100)
print('t=1 OK')
for line in Path('cores.txt').read_text().splitlines():
    l,t,s,b,q=map(int,line.split())
    assert l==6 and t==19 and len(str(b))==20 and s%10 and len(str(s))==19
    assert all(P(b+i*s)==q for i in range(l))
    assert all(v(q,j)<=v(s,j) for j in [3,7])
    k=max(1,v(q,2)-v(s,2),v(q,5)-v(s,5))
    assert s*10**k%q==0
    r=s*10**k//q
    a,c,d,e=(v(r,j) for j in [2,3,5,7])
    assert r==2**a*3**c*5**d*7**e
    bound=t+1+max(k,(2*a+3*c+6*d+6*e+5)//6)
    print('B',b,'k_min',k,'min digits >=',bound)
    assert bound>=39
assert len(set(Path('cores.txt').read_text().splitlines()))==6
print('OK')
