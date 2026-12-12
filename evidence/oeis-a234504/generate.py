"""Deterministic source generators. Each arithmetic claim uses the Lean kernel."""

def leaf(e,lit):
 lines=['module','public import Kernel','open Sun','set_option maxHeartbeats 0','set_option maxRecDepth 1000000']
 prev='(Run.start (e := '+str(e)+'))'
 n=0
 for i,x in [l.split() for l in lit.splitlines()[1:]]:
  k=int(i)-n
  lines.append(f'private theorem h{i} : Run {e} {i} 0x{x} :=\n  Run.more {k} {prev} (by decide +kernel)')
  prev=f'h{i}'
  n=int(i)
 if n!=e:raise ValueError(e)
 lines.append(f'public theorem Sun.w{e} : Witness {e} :=\n  close h{e} (by decide +kernel)\n#print axioms Sun.w{e}\n')
 return '\n'.join(lines)

def mask(es):
 b=bytearray(30000)
 for e in es:b[e//8]|=1<<(e%8)
 return int.from_bytes(b,'little')
def merge(ts,name):
 if len(ts)==1:return ts[0]
 n=len(ts)//2
 return '('+name+' '+merge(ts[:n],name)+' '+merge(ts[n:],name)+')'
def rangeproof(start,end,width=256):
 out=['module','public import Bitmap','namespace Sun','set_option maxHeartbeats 0','set_option maxRecDepth 1000000']
 proofs=[]
 for a in range(start,end,width):
  b=min(end,a+width)
  out.append(f'private theorem p{a} : Range bits {a} {b} := scan_range (i:={b-a}) (by decide +kernel)')
  proofs.append('p'+str(a))
 out.append(f'public theorem range{start} : Range bits {start} {end} :=\n  '+merge(proofs,'join'))
 out+=['#print axioms range'+str(start),'end Sun']
 return '\n'.join(out)+'\n'

def intervals():
 return [(a,min(a+4096,232185)) for a in range(1,232185,4096)]
def coverage():
 return 'module\npublic import Bitmap\n'+''.join(f'import R{a}\n' for a,b in intervals())+'namespace Sun\nset_option maxHeartbeats 0\npublic theorem allSplits : Range bits 1 232185 :=\n  '+merge([f'range{a}' for a,b in intervals()],'join')+'\n#print axioms allSplits\nend Sun\n'

def chunks(xs,n):
 return [xs[i:i+n] for i in range(0,len(xs),n)]

def checkmodule(label,bit,dependencies,goals):
 return ('module\npublic import Factor\n'+''.join(f'import {d}\n' for d in dependencies)+
         'namespace Sun\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n'+
         f'public theorem {label} : Safe 0x{bit:x} :=\n  repack {merge(goals,"combine")} (by decide +kernel)\n'+
         f'#print axioms {label}\nend Sun\n')
def fs(i,xs):
 pieces=['(factors_ok (xs := ['+','.join(f'({e},{d})' for e,d in batch)+']) (by decide +kernel))' for batch in chunks(xs,128)]
 return f'D{i}',checkmodule('f'+str(i),mask(e for e,d in xs),[],pieces)
def ws(i,xs):
 return f'P{i}',checkmodule('u'+str(i),mask(xs),['Power']+['W'+str(e) for e in xs],[f'(certify w{e} (by decide))' for e in xs])
def assemble(stem,thm,rows,group,each,sub):
 bit=mask(rows)
 return stem,checkmodule(thm,bit,[group+str(i) for i in range(len(chunks(rows,each)))],[sub+str(i) for i in range(len(chunks(rows,each)))])
