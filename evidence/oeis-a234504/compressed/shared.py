from pathlib import Path
import csv,math
rs=list(csv.DictReader(open('new.csv')))
E=[int(r['e']) for r in rs]
D=math.prod(int(r['divisor']) for r in rs)
mask=sum(1<<e for e in E)
Path('CurveBlock.lean').write_text(f'''module
public import Factor
namespace Sun.Compact
set_option maxHeartbeats 0
set_option maxRecDepth 10000
private def batchKey : ℕ := 0x{D:x}
private def batchExponents : List ℕ := [{", ".join(map(str,E))}]
private def hits := batchExponents.map (fun e => (e,Nat.gcd (2^e-5) batchKey))
public theorem curves : Safe 0x{mask:x} :=
  repack (factors_ok (xs := hits) (by decide +kernel)) (by decide +kernel)
#print axioms curves
end Sun.Compact
''')
