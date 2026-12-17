"""Positive definite forms, local orders and grouped Euler expansion."""
from math import gcd, isqrt
from collections import Counter
from bounds import check, FIELDS


def norm(d,x):
    a,b = x
    return a*a + (d%2)*a*b + ((d+1)//4)*b*b


def product(d,x,y):
    a,b = x
    c,e = y
    return a*c-((d+1)//4)*b*e,a*e+b*c+(d%2)*b*e


def minor(d,x,y):
    a,b = x
    c,e = y
    return gcd(norm(d,x),norm(d,y),a*e-b*c,a*(c+(d%2)*e)+((d+1)//4)*b*e)


def split(d,p):
    if p==2:
        return 1 if d<=31 else -1
    r = pow(-d,p//2,p)
    return -1 if r==p-1 else r


def forms(d):
    # Reduced positive primitive forms, with the usual boundary convention.
    return [(a,b,(b*b+d)//(4*a)) for a in range(1,isqrt(d//3)+1)
            for b in range(-a,a+1) if (b*b+d)%(4*a)==0
            and a<=(c:=(b*b+d)//(4*a)) and gcd(a,b,c)==1
            and (b>=0 or -b<a<c)]


def representations(d,n):
    for y in range(isqrt(4*n//d)+1):
        a = isqrt(4*n-d*y*y)
        if a*a==4*n-d*y*y and (a-d*y)%2==0:
            for z in sorted({a,-a}):
                x = (z-(d%2)*y)//2
                if y or x>0:
                    yield x,y


def minkowski(d):
    check(d in FIELDS and 4*d*100*10**14<66**2*31415926**2,'Minkowski bound')
    q = 2 if d<=31 else 3
    check(len(forms(d))==3 and not list(representations(d,q)),'three classes')
    check(list(representations(d,1))==[(1,0)],'units')
    check(list(representations(d,q*q))==[(q,0)],'no nonreal generator of square')
    gammas = [z for z in representations(d,q**3) if z[0]%q==0 and z[1]%q]
    check(len(gammas)==1,'cube')
    gamma, = gammas
    Q = [(q,0),(0,1)]
    for x in Q:
        for y in Q:
            check(minor(d,(q,0),product(d,x,(y[0]+y[1],-y[1])))==q*q,'Q conjugate')
            for z in Q:
                check(minor(d,gamma,product(d,product(d,x,y),z))==q**3,'cube generator')
    table = []
    for p in (2,3,5):
        for r in range(p):
            if (r*r-r+(d+1)//4)%p:
                continue
            # Reduce P=(p,theta-r) by successive translations and swaps.
            a,t = p,-r
            while True:
                t = (t+a//2)%a-a//2
                n = norm(d,(t,1))
                check(n%a==0,'form discriminant')
                if n>=a*a:
                    break
                a,t = n//a,-1-t
            check(a==q and t in (-1,0),'reduced prime')
            table.append((p,r,1-t))
    return q,gamma,table


def primes(limit):
    flag = bytearray([1])*(limit+1)
    for p in range(2,limit+1):
        if flag[p]:
            yield p
            if p*p<=limit:
                flag[p*p::p] = bytes((limit-p*p)//p+1)


def iroot(x,e):
    a,b = 0,1<<((x.bit_length()+e-1)//e)
    while a+1<b:
        u = (a+b)//2
        if u**e<=x:
            a = u
        else:
            b = u
    return a


def local(e,split_pair,nonprincipal):
    # Return coefficients (A,B) for A + B*(z+z^2) in Z[z]/(z^3-1).
    if not split_pair:
        return 1,0
    js = [0,e,*range(5,e-4)]
    if not nonprincipal:
        return len(js),0
    a = sum((2*j-e)%3==0 for j in js)
    return a,(len(js)-a)//2


def euler(d,b):
    cap = 1<<(2*b)
    limit = iroot(cap,5)
    factors = []
    count = 0
    for p in primes(limit):
        v = split(d,p)
        q = p*p if v<0 else p
        if q<=limit:
            count += 1+int(v>0)
            nonprincipal = v==1 and not any(representations(d,p))
            seq = []
            e = 5
            while q**e<=cap:
                seq.append(local(e,v==1,nonprincipal))
                e += 1
            factors.append((q**5,q,seq))
    factors.sort()
    hist = Counter()
    total = 0
    def visit(i,n,x,y):
        nonlocal total
        total += x+2*y
        if x:
            hist[n] += x
        for j in range(i,len(factors)):
            f,q,seq = factors[j]
            n1 = n*f
            if n1>cap:
                break
            for a,b1 in seq:
                if n1>cap:
                    break
                visit(j+1,n1,x*a+2*y*b1,x*b1+y*(a+b1))
                n1 *= q
    visit(0,1,1,0)
    return count,total,hist


def orders(d,x):
    # The smaller split valuation is the exponent in the content.
    n = norm(d,x)
    check(n>0,'nonzero')
    g = gcd(*x)
    p = 2
    exps = []
    while n>1:
        if p*p>n:
            p = n
        if n%p==0:
            e,m = 0,0
            while n%p==0:
                e += 1
                n //= p
            while g%p==0:
                m += 1
                g //= p
            v = split(d,p)
            if v<0:
                check(e==2*m,'inert')
                exps.append(m)
            elif v==0:
                check(e//2==m,'ramification')
                exps.append(e)
            else:
                exps.extend(a for a in [m,e-m] if a)
        p += 1
    return sorted(exps)


def small_join(d,b):
    # Enumerate signed points directly, without using ideal generators.
    limit = 1<<b
    pts = {(x,y) for x in range(-2*limit,2*limit+1) for y in range(-limit,limit+1)
           if 0<norm(d,(x,y))<=limit**2 and all(j>=5 for j in orders(d,(x,y)))}
    hits = {(x,y,(-x[0]-y[0],-x[1]-y[1])) for x in pts for y in pts
            if (-x[0]-y[0],-x[1]-y[1]) in pts and minor(d,x,y)==1}
    return pts,hits
