"""Cross-check generation, filtering and the two rational comparisons."""
import json
from itertools import combinations_with_replacement
from math import gcd, prod
from pathlib import Path
from struct import iter_unpack, pack
import pytest
import arithmetic as a
import bounds as h
import verify_zero_float as v

HERE = Path(__file__).resolve().parent
ALL = pytest.mark.parametrize('d',h.FIELDS)


@pytest.fixture(scope='session')
def binary(tmp_path_factory):
    return v.build(tmp_path_factory.mktemp('cpp'))


@ALL
def test_small_disk(binary,d):
    line,data,raw = v.execute(binary,d,7)
    points,hits = a.small_join(d,7)
    unsigned = set(iter_unpack('=qq',data))
    assert line.startswith('join ')
    assert points==unsigned|{(-x,-y) for x,y in unsigned}
    assert not raw and not hits


def fifth(d,p,r,x,y):
    # Recover the valuation from the norm and content, without any lifted roots.
    u,w = x[0]+y[0],x[1]+y[1]
    if (u,w)==(0,0):
        return True
    if d%p==0:
        return a.norm(d,(u,w))%p**5==0
    m = 0
    while u%p==w%p==0:
        m += 1
        u,w = u//p,w//p
    return m>=5 or ((u+r*w)%p==0 and a.norm(d,(u,w))%p**(5-m)==0)


@ALL
def test_full_join_counters(binary,d):
    line,data,raw = v.execute(binary,d,13)
    roots = [(p,r) for p in (2,3) for r in range(p)
             if (r*r-d%2*r+(d+1)//4)%p==0]
    groups = {}
    for x in iter_unpack('=qq',data):
        mask = sum(1<<j for j,(p,r) in enumerate(roots) if (x[0]+r*x[1])%p==0)
        groups.setdefault(mask,[]).append(x)
    def primes(m):
        return [v for i,v in enumerate(roots) if m&(1<<i)]
    def score(m):
        return len(groups[m])*prod(p**5 for p,_ in primes(m)),m
    def signed(m):
        return set(groups[m])|{(-u,-w) for u,w in groups[m]}
    pairs = hits = 0
    for masks in combinations_with_replacement(groups,3):
        if any(sum(u in primes(m) for m in masks) not in ([1] if u[0]==2 else [0,1])
               for u in roots):
            continue
        i,j,z = sorted(masks,key=score)
        target = signed(z)
        for x in groups[i]:
            for y in signed(j):
                allowed = all(fifth(d,p,r,x,y) for p,r in primes(z))
                pairs += allowed
                if (-x[0]-y[0],-x[1]-y[1]) in target:
                    assert allowed and a.minor(d,x,y)>1
                    hits += 1
    assert (pairs,hits,0)==tuple(map(int,line.split()[-3:])) and not raw


@ALL
def test_missing_and_repeated(binary,d):
    _,data,_ = v.execute(binary,d,10)
    with pytest.raises(ArithmeticError,match='anchor count'):
        v.validate(d,10,data[16:])
    with pytest.raises(ArithmeticError,match='duplicate'):
        v.validate(d,10,data[:16]+data[:-16])
    with pytest.raises(ArithmeticError,match='sign'):
        v.validate(d,10,pack('=qq',-1,0)+data[16:])


@ALL
def test_class_and_genus(d):
    assert len(a.forms(d))==3
    q,gamma,table = a.minkowski(d)
    assert not list(a.representations(d,q))
    assert a.minor(d,(q,0),(0,1))==q
    assert a.orders(d,gamma)==[3]
    assert a.orders(d,a.product(d,gamma,gamma))==[6]
    for p,r,cls in table:
        assert (p,(1-r)%p,3-cls) in table
        assert not list(a.representations(d,p))
    for e in range(5,45):
        x,y = a.local(e,True,True)
        assert x+2*y==2+max(0,e-9)
        assert x==sum((u-v)%3==0 and min(u,v) not in range(1,5)
                      for u in range(e+1) for v in [e-u])


@ALL
def test_unit_mode(binary,d):
    line,data,raw = v.execute(binary,d,13,'unit')
    pts = set(iter_unpack('=qq',data))
    pts |= {(-x,-y) for x,y in pts}
    assert int(line.split()[-3])==len(pts)
    assert not raw and not any((-1-x,-y) in pts for x,y in pts)


@ALL
def test_minors(d):
    t,c = d%2,(d+1)//4
    for x,y in [((3,-1),(7,2)),((8,0),(0,4)),((1,2),(-2,3)),((0,0),(0,0))]:
        cols = [z for u,w in [x,y] for z in [(u,w),(-c*w,u+t*w)]]
        assert a.minor(d,x,y)==gcd(*(r*v-s*u for r,s in cols for u,v in cols))
        assert a.norm(d,a.product(d,x,y))==a.norm(d,x)*a.norm(d,y)


@ALL
def test_opposite_and_unbalanced_split(d):
    q,g,_ = a.minkowski(d)
    assert a.minor(d,g,(g[0]+g[1],-g[1]))==1
    x = a.product(d,(q,0),a.product(d,g,g))
    assert a.norm(d,x)==q**8 and a.orders(d,x)==[1,7]
    assert not v.good_content(d,gcd(*x))
    assert a.orders(d,(q**5,0))==[5,5]


def test_fundamental_order():
    result = []
    for m in range(1,108):
        d = m if m%4==3 else 4*m
        if d<=107 and all(m%(j*j) for j in range(2,11)) and len(a.forms(d))==3:
            result.append(d)
    assert sorted(result)==list(h.FIELDS)


def load_reports():
    data = HERE.joinpath('endpoints.txt').read_text().strip()
    values = []
    while data:
        val,i = json.JSONDecoder().raw_decode(data)
        values.append(val)
        data = data[i:].strip()
    assert len(values)==5
    return values


def test_log_report():
    constants,logs,_,tests,roots = load_reports()
    assert roots==[1732050,1732051,3732051,267950,155114,64470,250061,198681]
    assert len(logs)==21 and len(tests)==16
    for u,w,a0,b0 in logs+tests:
        lo,hi = h.logq(h.F(u,w))
        assert b0==a0+1 and a0<h.S*lo<=h.S*hi<b0
    assert constants[1:3]==[h.S*h.infinity(k) for k in (5,6)]
    assert constants[3]==int(h.logq(h.F(513,512))[0]*h.S)//2+1
    assert constants[5]==h.S*h.fee()


@ALL
def test_caps(d):
    _,_,rows,_,_ = load_reports()
    (row,) = (r for r in rows if r[0]==d)
    _,b,n,c,t,u,ub,*cells = row
    assert (b,ub)==h.windows(d)
    assert (n,c)==h.reciprocal(d)
    assert h.F(t,u)==h.thin(d)<ub*h.logq(2)[0]
    assert all(h.cap(d,j)>h.cap(d,j+1) for j in range(5,120))
    assert n*h.gap(d)<=2*h.S*h.cap(d,n)
    assert (n+1)*h.gap(d)>2*h.S*h.cap(d,n+1)
    assert all((j-1)*h.cap(d,j)<c for j in range(5,n+1))
    for k in range(5,9):
        j = (k-5)*4
        x,y,num,den = cells[j:j+4]
        assert (x,y)==h.limits(d,k)
        assert h.F(num,100000*den)==h.cap(d,k)
        assert (y<=b)==(k>=6)


def test_constants():
    assert v.audit()==(0,0,0)
    h.constant_check()
    h.arch()
    h.local_check()
    assert len(h.margin_indices())==18


def test_pin():
    from hashlib import sha256
    assert sha256(HERE.joinpath('foundations.sha256').read_bytes()).hexdigest()=='dfe739c1ee8e8027e3605655d9f5e2dae8bbe340491610af41a76ab66d83e231'
