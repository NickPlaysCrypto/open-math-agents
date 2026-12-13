"""Rebuild all circuit theorems locally with Lean and Mathlib 4.33.1 on LEAN_PATH."""
from pathlib import Path
import sys,os,subprocess,re,shutil
root=Path(__file__).resolve().parent
os.chdir(root)
lean=shutil.which(sys.argv[1] if len(sys.argv)>1 else 'lean')
if not lean: raise ValueError('Lean not found')
os.environ['LEAN_PATH']=str(root)+os.pathsep+os.environ.get('LEAN_PATH','')
def check(x,msg):
    if not x: raise ValueError(msg)
generated=['Expression.lean','factorial-program.txt','optimized.json']
original=[Path(n).read_bytes() for n in generated]
for name in ['optimize.py','emit.py']:
    subprocess.run([sys.executable,'-B',name],check=True)
check([Path(n).read_bytes() for n in generated]==original,'circuit regeneration mismatch')
source=Path('Expression.lean').read_text()
check(sum(source.count('.'+op+' ') for op in ['add','mul','sub'])==12570,'unexpected number of shared gates')
for name in 'Height PrimeBand Scope PowerLift Formula Sound Finalize Expression Evaluation Cutoff Edge Verified Collective'.split():
    print('checking',name,flush=True)
    p=subprocess.run([lean,'-j1','-s','131072','-M','5500','-DwarningAsError=true','-o',name+'.olean',name+'.lean'],text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(p.stdout.strip(),flush=True)
    check(p.returncode==0 and 'sorry' not in p.stdout,name)
    for row in re.findall(r'depends on axioms: \[(.*?)\]',p.stdout):
        check(set(row.split(', '))<={'Quot.sound','Classical.choice','propext'},row)
    if name=='Collective':
        for n in ['pool_from_circuit','all_composite']:
            check(f"'FactorialCircuit.{n}' depends on axioms:" in p.stdout,n)
    if name=='Verified':
        for n in ['verified_output','misses_next','fails_after_three']:
            check(f"'FactorialCircuit.{n}' depends on axioms:" in p.stdout,n)
print('Circuit theorems passed.')
