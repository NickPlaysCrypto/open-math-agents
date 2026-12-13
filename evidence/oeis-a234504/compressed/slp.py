"""Generate one ordinary division-free integer circuit and evaluate it modulo any modulus."""
import math, json, collections, subprocess
from pathlib import Path
def primes(k):
    flags=bytearray([1])*(k+1)
    for p in range(2,k+1):
        if flags[p]:
            yield p
            for i in range(p*p,k+1,p):flags[i]=0
M=math.lcm(*range(1,321))
grid=sorted({((q+105)//210,abs(q-210*((q+105)//210))) for q in primes(7000) if q>320})
ops=[]
depth=[0,0]
class R:
    def __init__(self,id):self.id=id
    def gate(self,op,b):
        ops.append((op,self.id,b.id))
        depth.append(1+max(depth[self.id],depth[b.id]))
        return R(len(ops)+1)
    def __add__(self,b):return self.gate('+',b)
    def __sub__(self,b):return self.gate('-',b)
    def __mul__(self,b):return self.gate('*',b)
constants={1:R(0),2:R(1)}
def C(n):
    if n not in constants:constants[n]=C(n//2)+C(n-n//2)
    return constants[n]
base=C(31**3),C(24**3)
den=C(16*31**3*24)
neg=C(7**3*(3*31+24))
def double(P):
    x,z=P
    a,b=x+z,x-z
    aa,bb=a*a,b*b
    d=aa-bb
    db=den*bb
    return aa*db,d*(db-neg*d)
def add(P,Q,D):
    a,b=P;c,d=Q
    u,v=(a+b)*(c-d),(a-b)*(c+d)
    s,t=u+v,u-v
    return s*s*D[1],t*t*D[0]
P,Q=base,double(base)
for bit in bin(M)[3:]:
    mid=add(P,Q,base)
    P,Q=(mid,double(Q)) if bit=='1' else (double(P),mid)
B={1:P,2:double(P)}
B[3]=add(B[2],P,P)
for j in range(5,106,2):B[j]=add(B[j-2],B[2],B[j-4])
step=double(B[105])
G={1:step,2:double(step)}
for j in range(3,max(k for k,_ in grid)+1):
    G[j]=add(G[j-1],step,G[j-2])
out=P[1]
for i,j in grid:
    gx,gz=G[i];bx,bz=B[j]
    out=out*(gx*bz-gz*bx)
assert out.id==len(ops)+1
def evaluate(n):
    vals=[1,2]
    for op,i,j in ops:
        x,y=vals[i],vals[j]
        vals.append((x+y if op=='+' else x-y if op=='-' else x*y)%n)
    return vals[P[0].id],vals[P[1].id],vals[out.id]
def verify():
    # Check the exact coordinates and output against a second implementation.
    es=list(range(40,168))+[191,257,352,532,737,952,1023,1401,1777,2048,4096,6145]
    res=subprocess.run(['./circuit','2','audit'],input=''.join(f'{i}\n' for i in es),text=True,capture_output=True,check=True)
    seen=set()
    for row in res.stdout.splitlines():
        e,g,x,z,o,mult=map(int,row.split())
        n=(1<<e)-5
        assert (x,z,o)==evaluate(n) and math.gcd(o,n)==g and mult==6035
        seen.add(e)
    assert sorted(seen)==es
    print('independent circuit comparisons',len(es),flush=True)
def coverage():
    ps=list(primes(10000))
    prod=math.prod(ps)
    v=evaluate(prod)[-1]
    ok=[p for p in ps if v%p==0];bad=[p for p in ps if v%p]
    lost=bad[0] if bad else None
    print('coverage',len(ok),'of',len(ps),'first miss',lost,'first uncovered',bad[:12],flush=True)
    print('larger hits',ok[-8:],flush=True)
    assert v==0 and evaluate(83869)[-1]==66767
    Path('coverage.csv').write_text('p,divides\n'+''.join(f'{p},{int(v%p==0)}\n' for p in ps))
    return dict(support=len(ok),primes_tested=len(ps),first_miss=lost,nonzero_mod=83869,residue=66767)
def check_hits():
    data=[]
    for line in open('hits.txt'):
        e,g,f,count=map(int,line.split())
        x,z,o=evaluate(g)
        assert (1<<e)-5>g>1 and pow(2,e,g)==5%g and ((1<<e)-5)%g==0
        assert o==0 and math.gcd(g,z)==f and count==6035
        data.append(e)
    assert len(set(data))==len(data)
    print('verified modulo each hit',len(data),flush=True)
if __name__=='__main__':
    info=dict(gates=len(ops),depth=depth[-1],gate_counts=dict(collections.Counter(o for o,i,j in ops)),outputs=[P[0].id,P[1].id,out.id],scalar_bits=M.bit_length(),pairs=len(grid))
    print(info,flush=True)
    Path('program.txt').write_text(''.join(f'{op} {i} {j}\n' for op,i,j in ops))
    verify()
    info.update(coverage())
    check_hits()
    Path('program.json').write_text(json.dumps(info,indent=2)+'\n')
