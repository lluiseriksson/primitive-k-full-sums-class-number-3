"""Recompute both comparisons, validate all anchors and repeat the joins."""
import ast
from functools import cache
from math import gcd
from struct import iter_unpack
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import bounds
from bounds import check, FIELDS
from arithmetic import minkowski,forms,euler,primes,iroot,norm,minor,orders

HERE = Path(__file__).resolve().parent
BITS = max(bounds.windows(d)[1] for d in FIELDS)


def audit():
    nodes = [node for path in sorted(HERE.rglob('*.py'))
             for node in ast.walk(ast.parse(path.read_text()))]
    return (sum(isinstance(n,ast.Constant) and isinstance(n.value,(float,complex)) for n in nodes),
            sum(isinstance(n,ast.Div) for n in nodes),
            sum(isinstance(n,ast.Call) and getattr(n.func,'id','') in
                ('float','complex','eval','exec') for n in nodes))


def build(tmp):
    path = str(Path(tmp).joinpath('join'))
    run(['g++','-std=c++20','-O3','-march=native','-Wall','-Wextra','-Werror',
         '-ftrapv',str(HERE.joinpath('join.cpp')),'-o',path],check=True)
    return path


@cache
def good_content(d,g):
    if not 1<=g<=1<<BITS:
        return False
    while (r:=gcd(g,d))>1:
        g //= r
    for p in primes(iroot(g,5)):
        if g==1:
            break
        if g%p==0:
            if g%(p**5):
                return False
            while g%p==0:
                g //= p
    return g==1


def validate(d,b,data,mode='join'):
    p,total,hist = euler(d,b)
    count = sum(hist.values())
    checksum = sum(n*j for n,j in hist.items())%(1<<64)
    check(count*16==len(data),'anchor count')
    seen = set()
    for x in iter_unpack('=qq',data):
        check(x>(0,0) and x not in seen,'sign or duplicate')
        seen.add(x)
        n = norm(d,x)
        check(hist[n]>0,'Euler support or multiplicity')
        hist[n] -= 1
        check(good_content(d,gcd(*x)),'coordinate content')
    check(not any(hist.values()),'Euler remainder')
    if mode=='unit':
        # Any unit relation gives two canonical vectors differing by 1
        # or summing to 1 after the common sign is chosen.
        for a,b0 in seen:
            check((a+1,b0) not in seen and (1-a,-b0) not in seen,'unit relation')
    return p,total,count,checksum


def execute(cmd,d,b,mode='join'):
    with TemporaryDirectory() as work:
        path = Path(work).joinpath('anchors')
        out = run([cmd,str(d),str(b),str(path),mode],capture_output=True,check=True,text=True).stdout
        data = path.read_bytes()
        *lines,last = out.splitlines()
        tag,*values = last.split()
        r,k,s,p,total,n,c1,c2,digest,pairs,hits,raw = map(int,values)
        check(tag==mode and (r,k,s)==(d,5,b),'identity')
        check((p,total,n,digest)==validate(d,b,data,mode),'Euler comparison')
        check(n+2*c1==total and c1==c2,'class counts')
        if mode=='unit':
            check(pairs==2*n,'unit census')
        check(raw==len(lines) and raw<=hits<=pairs,'join counters')
        for line in lines:
            tag,*coords = line.split()
            check(tag=='hit' and len(coords)==6,'hit format')
            t = tuple(tuple(map(int,coords[j:j+2])) for j in (0,2,4))
            check(all(sum(z)==0 for z in zip(*t)),'sum')
            check(all(minor(d,t[i],t[i-1])==1 for i in range(3)),'primitive')
            check(all(norm(d,x)<=1<<(2*b) and all(j>=5 for j in orders(d,x)) for x in t),'orders')
        return last,data,lines


def report(cmd):
    check(audit()==(0,0,0),'AST')
    print('AST=(0,0,0)')
    print('d reduced_forms (q,gamma,small primes (p,root,class))')
    for d in FIELDS:
        print(d,forms(d),minkowski(d))
    bounds.verify()
    print('Calibration margin floors at scale 10^16',bounds.margin_indices())
    print('mode d k bits prime_ideals all_ideals principal class1 class2 norm_sum_mod_2^64 pairs hits primitive_hits')
    for d in FIELDS:
        b,u = bounds.windows(d)
        for mode,limit in [('join',b),('unit',u)]:
            line,data,hits = execute(cmd,d,limit,mode)
            del data
            check(not hits,('new primitive solution',d,hits))
            print(line,flush=True)
        start = next(k for k in range(5,9) if bounds.limits(d,k)[1]<=b)
        check(start==6,'first coverage')
        print(f'  classes=0 k0={start} open k=5 above 2^{b} with min>1')
    print('All checks passed.')


if __name__=='__main__':
    with TemporaryDirectory() as tmp:
        report(build(tmp))
