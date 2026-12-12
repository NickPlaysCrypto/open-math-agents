"""Replay A234504 in a new directory with Lean 4, Mathlib, C++17 and 64-bit GMP."""
import argparse, concurrent.futures, hashlib, os, re, shutil, subprocess
from pathlib import Path
import generate as g

ROOT = Path(__file__).resolve().parent
LEAN = shutil.which("lean")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FILES = ["Kernel", "Count", "Power", "Factor", "Final", "OMA"]

def check(condition, why):
    if not condition:
        raise ValueError(why)

def data(file):
    div = [0]+list(map(int,Path(file).read_text().splitlines()))
    check(len(div) == 232186, "sieve length")
    phi = list(range(232185))
    for p in range(2,len(phi)):
        if phi[p] == p:
            for j in range(p,len(phi),p):
                phi[j] -= phi[j]//p
    es = sorted({phi[k]+phi[-k]//4 for k in range(1,232185) if phi[-k]%4==0})
    fac = [(e,div[e]) for e in es if div[e]]
    tests = [e for e in es if not div[e]]
    check((len(es),len(fac),len(tests)) == (86414,76646,9768),"unexpected counts")
    check(all(1<d<=10**8 and pow(2,e,d)==5%d for e,d in fac),"invalid divisor")
    return es,fac,tests

def bitmap(es):
    return f'module\npublic import Count\n@[expose] public def Sun.bits : Nat := 0x{g.mask(es):x}\n'

def sources(es,fac,tests):
    yield 'Bitmap',bitmap(es)
    for a,b in g.intervals():
        yield f'R{a}',g.rangeproof(a,b)
    yield 'Coverage',g.coverage()
    for i,rows in enumerate(g.chunks(fac,1024)):
        yield g.fs(i,rows)
    yield g.assemble('Divisors','allFactors',[e for e,d in fac],'D',1024,'f')
    for i,rows in enumerate(g.chunks(tests,128)):
        yield g.ws(i,rows)
    yield g.assemble('Witnesses','allFermat',tests,'P',128,'u')

def checked(stem,source=None,probe=True):
    path=Path(stem+'.lean')
    if source is not None:
        path.write_text(source)
    args=[LEAN,'-j1','-s','131072','-DwarningAsError=true','-o',stem+'.olean',str(path)]
    result=subprocess.run(args,text=True,capture_output=True)
    msg=result.stdout+result.stderr
    Path(stem+'.log').write_text(msg)
    if result.returncode or 'sorryAx' in msg or 'error:' in msg:
        raise RuntimeError(stem+' failed. '+msg[:250])
    if probe:
        matches=re.findall(r"depends on axioms: \[([^\]]*)\]",msg)
        check(matches or 'does not depend on any axioms' in msg,'no axiom check for '+stem)
        for row in matches:
            check(set(row.split(', ')) <= ALLOWED,'unexpected axioms for '+stem)
    if stem in ('Coverage','Divisors','Witnesses','Final','OMA'):
        print(msg.strip(),flush=True)

def leaf(e):
    res=subprocess.run(['./stage',str(e),'4096'],capture_output=True,text=True,check=True)
    checked('W'+str(e),g.leaf(e,res.stdout))

def pool(items,jobs,action):
    with concurrent.futures.ThreadPoolExecutor(jobs) as executor:
        futures=[executor.submit(action,x) for x in items]
        try:
            for i,f in enumerate(concurrent.futures.as_completed(futures),1):
                f.result()
                if i%50==0 or i==len(items):
                    print(f'{i}/{len(items)} modules finished',flush=True)
        except BaseException:
            for f in futures:
                f.cancel()
            raise

def source_hash(paths):
    h=hashlib.sha256()
    for f in sorted(paths,key=lambda p:p.name):
        h.update((hashlib.sha256(f.read_bytes()).hexdigest()+'  '+f.name+'\n').encode())
    return h.hexdigest()

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--jobs',type=int,default=2)
    ap.add_argument('--output',type=Path,required=True,help='new directory, must not exist')
    ap.add_argument('--statement',type=Path,help='original statements/oeis-a234504.lean for the exact wrapper')
    ap.add_argument('--full',action='store_true',help='check all cases, otherwise only a smoke test')
    args=ap.parse_args()
    check(args.jobs>0 and LEAN,'require Lean and a positive worker count')
    if args.statement:
        statement=args.statement.read_bytes()
        blob=b"blob "+str(len(statement)).encode()+b"\0"+statement
        check(hashlib.sha1(blob).hexdigest()=='b46dcf3d198154580e1affa955ce3db57ad8848d','unexpected upstream statement')
    args.output.mkdir(parents=True,exist_ok=False)
    old=os.getcwd()
    parts=[os.path.abspath(p) for p in os.environ.get('LEAN_PATH','').split(os.pathsep) if p]
    os.chdir(args.output)
    os.environ['LEAN_PATH']=os.pathsep.join([os.getcwd(),*parts])
    for stem in FILES:
        shutil.copyfile(ROOT/(stem+'.lean'),stem+'.lean')
    subprocess.run(['c++','-O3','-std=c++17',str(ROOT/'sieve.cpp'),'-o','sieve'],check=True)
    flags=[]
    if Path('/opt/homebrew/include/gmp.h').exists():
        flags=['-I/opt/homebrew/include','-L/opt/homebrew/lib']
    subprocess.run(['cc','-O3',str(ROOT/'stage.c'),*flags,'-lgmp','-o','stage'],check=True)
    with open('factors.txt','w') as out:
        subprocess.run(['./sieve','232185','100000000','5'],stdout=out,check=True)
    es,fac,tests=data('factors.txt')
    checked('Kernel',probe=False)
    checked('Count',probe=False)
    checked('Bitmap',bitmap(es),False)
    checked('Factor')
    checked('Power')
    if not args.full:
        checked('R1',g.rangeproof(1,257))
        checked(*g.fs(0,fac[:1024]))
        leaf(tests[0])
        checked(*g.ws(0,tests[:1]))
        print('Smoke test passed. No full theorem was checked.')
        return
    generated=dict(sources(es,fac,tests))
    for prefix,top in [('R','Coverage'),('D','Divisors')]:
        names=[k for k in generated if k[0]==prefix and k[1:].isdigit()]
        pool(names,args.jobs,lambda k:checked(k,generated[k]))
        checked(top,generated[top])
    pool(tests[::-1],args.jobs,leaf)
    names=[k for k in generated if k.startswith('P')]
    pool(names,args.jobs,lambda k:checked(k,generated[k]))
    checked('Witnesses',generated['Witnesses'])
    checked('Final')
    if args.statement:
        Path('OMAStatements').mkdir()
        src=Path('OMAStatements/S_oeis_a234504.lean')
        src.write_bytes(statement)
        subprocess.run([LEAN,'-o',str(src.with_suffix('.olean')),str(src)],check=True)
        checked('OMA')
    digest=source_hash(Path('.').glob('*.lean'))
    print('Lean source set SHA-256',digest,flush=True)
    if (ROOT/'proof.sha256').exists():
        check(digest==(ROOT/'proof.sha256').read_text().strip(),'source set differs')
if __name__=='__main__':
    main()
