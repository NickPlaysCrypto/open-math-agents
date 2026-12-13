"""Direct checks of the new divisors, support table, and costs. Run without -O."""
from pathlib import Path
import csv,json,math,re,sys,subprocess
from slp import primes,evaluate,check_hits
assert __debug__
def divisors():
    start=list(map(int,open('targets.txt')))
    assert len(start)==len(set(start))==6954 and sum(start)==731051546
    assert sorted(start)==start==sorted(map(int,open('shuffled.txt')))
    assert all(e%2==0 and e>=22 for e in start)
    rows=sorted(tuple(map(int,s.split())) for s in open('hits.txt'))
    exps={r[0] for r in rows}
    assert len(rows)==len(exps) and exps.issubset(start)
    log=Path('run.log').read_text()
    assert f'done 6954/6954 {len(rows)} hits' in log and 'saturated' not in log
    check_hits()
    # Re-evaluate all reported gcds, then verify them in the host language.
    if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
    proc=subprocess.run(['./circuit','3','audit'],input=''.join(f'{e}\n' for e in sorted(exps)),capture_output=True,text=True,check=True)
    found=[]
    for s in proc.stdout.splitlines():
        e,g,x,z,c,count=map(int,s.split())
        n=(1<<e)-5
        assert 0<=c<n and math.gcd(n,c)==g==math.gcd(n,pow(c,16,n))
        found.append((e,g,math.gcd(g,z),count))
    assert sorted(found)==rows
    with open('new.csv','w') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(['e','divisor','stage1_gcd'])
        w.writerows([row[:3] for row in rows])
    left=sorted(set(start)-exps)
    Path('remaining.txt').write_text(''.join(f'{e}\n' for e in left))
    n=232185
    phi=list(range(n+1))
    for p in primes(n):
        for i in range(p,n+1,p):phi[i]-=phi[i]//p
    parts=[phi[k]+phi[n-k]//4 for k in range(1,n) if phi[n-k]%4==0]
    assert len(set(parts))==86414 and set(start)<=set(parts)
    return dict(initial=len(start),stage1=sum(f>1 for _,g,f,_ in rows),stage2_only=sum(f==1 for _,g,f,_ in rows),new=len(exps),splits=sum(e in exps for e in parts),saved=sum(exps),left=len(left),squares=sum(left),min_factor=min(row[1] for row in rows),max_factor=max(row[1] for row in rows),initial_bounds=dict(factorial_depth_sum=sum(e-2+(e-1).bit_length()-1 for e in start),prime_support_depth_sum=sum(start),half_depth_sum=sum(start)//2))
def support():
    ps=list(primes(100000))
    rows=[(int(r['p']),int(r['residue'])) for r in csv.DictReader(open('support.csv'))]
    assert [p for p,r in rows]==ps and all(0<=r<p for p,r in rows)
    missed=[p for p,r in rows if r]
    assert missed[0]==83869 and evaluate(83869)[-1]==dict(rows)[83869]==66767
    lines=Path('factorial-program.txt').read_text().splitlines()
    assert len(lines)==12574
    vals=[1,2]
    for op,i,j in (s.split() for s in lines):
        u,v=vals[int(i)],vals[int(j)]
        vals.append(({'+':u+v,'-':u-v,'*':u*v}[op])%83869)
    assert vals[-5]==66767 and vals[-1]==pow(66767,16,83869)!=0
    assert Path('direct.log').read_text().splitlines()==[f'j={j} zero modulo 83868! = {int(j==4)}' for j in range(5)]
    assert 'first zero mod factorial at square 4' in Path('factorial.log').read_text()
    return dict(tested=len(ps),missed=len(missed),primes_covered_through_83868=ps.index(missed[0]),first_miss=missed[0],final_residue=vals[-1])
if __name__=='__main__':
    stats=divisors()
    stats.update(support())
    print(stats)
    Path('stats.json').write_text(json.dumps(stats,indent=2)+'\n')
