"""Exact check of scaling-class exhaustion. Uses only Python's standard library.
Run verify.cpp separately to check consecutive status of the successes.
"""
from math import gcd,isqrt,prod
def require(test):
    if not test: raise ValueError("certificate check failed")
def read(name):
    with open(name+".txt",encoding='ascii') as f:
        return [tuple(map(int,l.split())) for l in f]
def factor(n):
    p=2
    while p*p<=n:
        e=0
        while n%p==0:
            e+=1
            n//=p
        if e:yield p,e
        p+=1
    if n>1:yield n,1
def root(t):return tuple(n//gcd(*t) for n in t)
def squareless(t):return all(isqrt(n)**2!=n for n in t)
accepted=[r[:3] for r in read('witnesses')]
good=set(accepted)
require(len(accepted)==len(good)==643)
rejected=set()
for x,m,y,a,b in read('excluded'):
    v=a*a*b**3
    require(a>0 and b>0 and x<v<y and v!=m)
    require((x,m,y) not in rejected)
    rejected.add((x,m,y))
require(not (good & rejected))
all_ap=set()
classes={}
minima=[]
for x,m,y,s in read('families'):
    t=(x,m,y)
    require(0<x<m<y and x+y==2*m and gcd(*t)==1 and t not in classes)
    require(s>0 and all(e==1 and any(z%p==0 and z%(p*p)!=0 for z in t)
                        for p,e in factor(s)))
    classes[t]=s
    if tuple(s*s*z for z in t) in good and squareless(t):
        minima.append((s,s*s*m))
    # Every powerful multiplier is s^2 times j. Any prime of exponent one
    # in j must divide s. Testing this condition suffices for coverage.
    for j in range(1,(4*m-1)//((m-x)*s)**2+1):
        if all(e>1 or s%p==0 for p,e in factor(j)):
            all_ap.add(tuple(s*s*j*z for z in t))
require(all_ap==good | rejected)
require(len(classes)==40 and set(classes)=={root(t) for t in good})
old=set(read('arevalo'))
require(len(old)==16 and old=={root(t) for t in good if t[2]<=10**19})
require(sum(root(t) in old for t in good)==449)
print('Admissible under the step bound, rejected, accepted:',len(all_ap),len(rejected),len(good))
print('Squareless triples, classes containing one:',sum(map(squareless,good)),len({root(t) for t in good if squareless(t)}))
print('Squareless at forced minimum (s, center):',minima)
print('Pairwise coprime:',[t for t in good if gcd(t[0],t[1])==gcd(t[0],t[2])==1])
print('exponent   count   classes')
for i in [19,20,22,24,26,30,33,36]:
    sub=[t for t in good if t[2]<=10**i]
    print(i,len(sub),len(set(map(root,sub))))
