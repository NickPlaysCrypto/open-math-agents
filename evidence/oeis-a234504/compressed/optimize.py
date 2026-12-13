"""Share common gates, delete dead gates and balance the product. No change of integer."""
from slp import ops, P, out, grid
import json,collections
from pathlib import Path
def optimize():
    gates=[]
    ids={}
    def gate(op,i,j):
        if op!='-' and i>j:i,j=j,i
        t=op,i,j
        if t not in ids:
            ids[t]=2+len(gates)
            gates.append(t)
        return ids[t]
    # Unwrap the final product, then rebuild it with the same factors.
    factors=[]
    top=out.id
    for _ in grid:
        op,l,r=ops[top-2]
        assert op=='*'
        factors.append(r)
        top=l
    assert top==P[1].id
    factors.append(top)
    rename={0:0,1:1}
    def convert(i):
        if i not in rename:
            op,a,b=ops[i-2]
            rename[i]=gate(op,convert(a),convert(b))
        return rename[i]
    import sys
    sys.setrecursionlimit(25000)
    layer=[convert(i) for i in reversed(factors)]
    while len(layer)>1:
        layer=[gate('*',layer[j],layer[j+1]) if j+1<len(layer) else layer[j] for j in range(0,len(layer),2)]
    target=layer[0]
    assert target==len(gates)+1
    depth=[0,0]
    for op,a,b in gates:depth.append(1+max(depth[a],depth[b]))
    for _ in range(4):
        target=gate('*',target,target)
        depth.append(depth[-1]+1)
    assert target==len(gates)+1
    Path('factorial-program.txt').write_text(''.join(f'{op} {i} {j}\n' for op,i,j in gates))
    info=dict(gates=len(gates),depth=depth[-1],counts=dict(collections.Counter(g[0] for g in gates)),base_gates=len(gates)-4,output=target)
    print(info)
    Path('optimized.json').write_text(json.dumps(info,indent=2)+'\n')
if __name__=='__main__':optimize()
