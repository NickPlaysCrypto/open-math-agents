"""Turn the public register file into a shared Lean expression. Factor hints are untrusted."""
from slp import primes
from pathlib import Path
from collections import Counter
from math import prod
k=83868
def vp(k,p):
    total=0
    while k:
        k//=p
        total+=k
    return total
m=prod(p**((vp(k,p)+15)//16) for p in primes(k))
ops=[(op,int(x),int(y)) for op,x,y in (s.split() for s in open('factorial-program.txt'))]
z=len(ops)+1-4
assert all(ops[i-2]==('*',i-1,i-1) for i in range(z+1,z+5))
print('root modulus bits',m.bit_length())
fan=Counter(u for _,a,b in ops for u in (a,b))
terms=['.one','.two']
sizes=[1,1]
lines=['import Formula','namespace FactorialCircuit', 'noncomputable section']
for i,(op,a,b) in enumerate(ops[:-4],2):
    s='(.'+{'+':'add','-':'sub','*':'mul'}[op]+' '+terms[a]+' '+terms[b]+')'
    w=sizes[a]+sizes[b]+1
    if w>=35 or fan[i]>1 or i==z:
        n='baseExpression' if i==z else f'r{i}'
        lines.append('def '+n+' : E := '+s)
        s=n
        w=1
    terms.append(s)
    sizes.append(w)
lines += ['def modulus : ℕ := 0x'+format(m,'x'),'end','end FactorialCircuit']
Path('Expression.lean').write_text('\n'.join(lines)+'\n')
