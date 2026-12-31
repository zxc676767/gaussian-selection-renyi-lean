"""Export 384 x 31 angular residual enclosures. Run with Python 3.11+.
Only public Lean source data are read. All exported numbers are integers.
Lean checks the column theorems independently of this optional table.
"""
import sys,re,hashlib
from pathlib import Path
from ast import literal_eval
from decimal import Decimal,localcontext
from math import factorial
if not __debug__: raise RuntimeError("Keep assertions enabled")
sys.set_int_max_str_digits(0)
here=Path(__file__).resolve().parent
def lean(name):
    return (here/(name+'.lean')).read_text(encoding='utf-8-sig')
def integers(file,key):
    data=lean(file).split('def '+key,1)[1].split(':=',1)[1]
    return list(map(int,re.findall(r'-?\d+',data.split('[',1)[1].split(']',1)[0])))

D=10**100
S=10**125
H=1<<431
RAD=2*H
N=10**127
O=(0,0)
ONE=(D,D)
ticks=integers('ZoneMesh','zoneTick')
qxs=integers('ZoneQUniqueTable','zoneQBracket')
qws=integers('ZoneQUniqueValues','zoneQWBracket')
cuts=integers('GridFixedIndex','gridFixedCuts1000')
rates=integers('GridFixedIndex','gridFixedRates1000')
ends=[(None if a=='none' else int(a[5:]),int(b)) for a,b in
      re.findall(r'\((none|some \d+),(\d+)\)',lean('Cert8Jobs'))]
assert len(ticks)==56 and len(qxs)==len(qws)==64 and len(cuts)==21 and len(rates)==22 and len(ends)==31
steps=[tuple(map(int,p)) for p in re.findall(r'\((-?\d+),(\d+)\)',lean('Rates8Panel').split('def cert8Sweep')[0])]
assert steps==list(zip(cuts,[b-a for a,b in zip(rates,rates[1:])]))
packs=list(map(int,re.findall(r'\d{5000,}',lean('Cert8Atlas'))))
assert len(packs)==1472
atlas=[[(p>>(432*k))%RAD for k in range(38,-1,-1)] for p in packs]
fits=[list(map(int,s.split(',')))[::-1] for s in re.findall(r'\| [0-9]+ => \[([^\]]+)\]',lean('Cert8Long'))]
assert len(fits)==31 and all(len(a)==112 for a in fits)
a0=int(re.search(r'\| 8 => (\d+)',lean('Cert8Phase'))[1])
b0=int(re.search(r'cert8Bsin : Nat := (\d+)',lean('Cert8Phase'))[1])
a,b=N,0
phase=[]
for _ in range(1536):
    phase.append(a)
    a,b=(a*a0-b*b0)//N,(a*b0+b*a0)//N

def bracket(a,b,d): return (a*D//d,b*D//d+1)
def rat(a,d): return bracket(a,a,d)
def add(a,b): return a[0]+b[0],a[1]+b[1]
def sub(a,b): return a[0]-b[1],a[1]-b[0]
def mul(a,b):
    z=(a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1])
    return min(z)//D,max(z)//D+1
def power(a,n):
    t=ONE
    for _ in range(n):t=mul(t,a)
    return t
def quick(a,n,d):
    if d==0:return power(a,n)
    t=quick(a,n//2,d-1)
    t=mul(t,t)
    return mul(a,t) if n%2 else t
def omega_int(x):
    assert -23*D<=x<=23*D
    j,z=divmod(32*x+736*D,D)
    if j==1472:j,z=1471,D
    v=0
    h=(D-z)*H
    for k,t in enumerate(atlas[j]):
        v=t+(h*k+z*v)//D
    return v-39*H
def omega(a):
    x=max(-23*D,min(23*D,a[0]))
    z=omega_int(x)//(10**25)
    r=max(x-a[0],a[1]-x)+10**34
    return z-r,z+1+r
def phi(a):
    r=omega(a);s=omega(sub(O,a))
    u=r[1]+s[1];l=r[0]+s[0]
    return max(0,s[0]*D//u),s[1]*D//l+1 if l>0 else D
def root(a):
    with localcontext() as ctx:
        ctx.prec=120
        lo,hi=[int(D*(Decimal(v)/D)**Decimal('0.001')) for v in a]
    lo-=10**27
    hi+=10**27
    assert 0<=lo<=hi
    assert quick((lo,lo),1000,10)[1]<=a[0]
    assert a[1]<=quick((hi,hi),1000,10)[0]
    return lo,hi
def weight_data():
    rc={c:root(phi(rat(c,1000))) for c in cuts}
    rs=[];panels=[]
    for i in range(55):
        k=sum(ticks[i]>=3*c for c in cuts)
        f=ONE
        for u in reversed(range(k,len(cuts))):
            f=mul(f,quick(rc[cuts[u]],rates[u+1]-rates[u],12))
        half=rat(ticks[i+1]-ticks[i],6000)
        mid=rat(ticks[i+1]+ticks[i],6000)
        rows=[]
        for a,b in zip(qxs,qws):
            t=add(mul(half,bracket(a,a+1,10**120)),mid)
            w=bracket(b,b+1,10**95)
            r=root(phi(t))
            rs.append(r)
            w=mul(mul(mul(half,w),f),quick(r,rates[k],12))
            rows.append((t,w))
        panels.append(rows)
    return rc,rs,panels

def expbox(a):
    z=mul(a,rat(1,32))
    p=ONE
    y=O
    for i in range(96):
        y=add(y,mul(p,rat(1,factorial(i))))
        p=mul(p,z)
    lo,hi=power(y,32)
    return lo-1,hi+1

def lq(t,w):
    l=add(t,w)
    return l,sub(power(l,2),sub(ONE,mul(l,w)))

def scalar(y,e,d,r,u,q,f,m):
    h=rat(91,1000)
    j=sub(ONE,mul(mul(h,power(y,2)),rat(1,2)))
    a=mul(mul(r,sub(m,mul(u,f))),f)
    b=mul(d,sub(mul(q,power(f,2)),mul(rat(77,100),power(m,2))))
    return mul(e,add(mul(j,add(a,b)),mul(mul(mul(mul(h,y),m),f),d)))

def column(j,panels,parts,rows):
    n=3*phase[2*j+1]
    y=bracket(n-3*10**7,n+3*10**7,N)
    e=expbox(mul((-10*D,-10*D),y))
    sums={}
    F=M=Q=O
    for i in reversed(range(55)):
        old=F,M,Q
        for t,w in panels[i]:
            z=sub(t,y)
            a=omega(z)
            l,q=lq(z,a)
            F=add(F,mul(w,a))
            M=add(M,mul(w,mul(a,l)))
            Q=add(Q,mul(w,mul(a,q)))
        sums[i]=F,M,Q
        if parts is not None:
            parts[i]=tuple((x-u,y-v) for (x,y),(u,v) in zip(sums[i],old))
    bound=width=0
    for i,(c,b) in enumerate(ends):
        if c is None:u=q=O
        else:
            z=sub(rat(ticks[c],3000),y)
            u,q=lq(z,omega(z))
        f,m,_=sums[b]
        F,M,Q=sums[c or 0]
        l,r=scalar(y,e,sub(M,mul(u,F)),sub(Q,mul(q,F)),u,q,f,m)
        h=sum(v*phase[(k*(2*j+1))%1536] for k,v in enumerate(fits[i]))
        x,z=rat(h+5*N*10**22,N*10**40)
        delta=max(r-x,z-l)
        assert delta<=9*10**64,(i,j,delta)
        assert l<=r and x<=z and delta>=0
        # Enlarge the interval by one unit of 10^-100 at each end.
        # cert8_rational bounds the cosine fit correction by 10^-110.
        lower,upper=l-z-1,r-x+1
        assert max(abs(lower),abs(upper))==delta+1<10**65
        rows.append((j,i,lower,upper))
        bound=max(bound,delta)
        width=max(width,r-l)
    return bound,width

def export():
    rc,rs,panels=weight_data()
    rows=[]
    for j in range(384):
        parts={}
        column(j,panels,parts,rows)
        name="Cert8Chunk" if j==0 else f"Cert8Node{j:03d}"
        label="cert8Stored" if j==0 else f"cert8Stored{j:03d}"
        block=lean(name).split("def "+label+" ",1)[1]
        pairs=re.findall(r"^  \| (\d+) => (.*)$",block,re.M)
        assert len(pairs)==55
        assert parts=={int(i):literal_eval(v) for i,v in pairs},j
        if (j+1)%32==0:print("Rechecked",j+1,"columns",flush=True)
    assert len(rows)==11904 and all((j,i)==divmod(k,31) for k,(j,i,l,u) in enumerate(rows))
    header="column_j\trow_i\tlower_times_10pow100\tupper_times_10pow100\n"
    data=(header+"".join("%d\t%d\t%d\t%d\n"%r for r in rows)).encode("ascii")
    dest=here/"Cert8Residuals.tsv"
    if dest.exists():
        assert data==dest.read_bytes(),"Existing table differs"
    else:
        with dest.open("xb") as f:f.write(data)
    print("SHA-256",hashlib.sha256(data).hexdigest())
    print("Largest absolute endpoint",max((max(abs(l),abs(u)),j,i) for j,i,l,u in rows))

if __name__=="__main__":export()
