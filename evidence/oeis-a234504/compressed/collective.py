from math import prod,gcd
from pathlib import Path
import csv
data=list(csv.DictReader(open('new.csv')))
es=[int(r['e']) for r in data]
ds=[int(r['divisor']) for r in data]
D=prod(ds)
assert len(set(es))==len(es)==31
assert all(gcd((1<<e)-5,D)==d for e,d in zip(es,ds))
assert all(gcd(D//d,d)==1 for d in ds)
print(D.bit_length(),min(es),len(str(D)))
Path('Collective.lean').write_text('''import Verified
import Scope

namespace FactorialCircuit
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def selected : List ℕ := ['''+', '.join(map(str,es))+''']
def pool : ℕ := 0x'''+format(D,'x')+'''

def meets (d e : ℕ) : Bool :=
  decide (d < 2^e - 5) && decide (1 < Nat.gcd (2^e - 5) d)

theorem pool_from_circuit : pool ∣ baseExpression.value.natAbs :=
  (baseExpression.divides_iff (by decide +kernel : 2 < pool)).mpr (by decide +kernel)

theorem all_meet : selected.all (meets pool) = true := by decide +kernel

theorem collective {l : List ℕ} {d : ℕ} (hd : 0 < d) (ok : l.all (meets d) = true) :
    ∀ e ∈ l, ¬ Nat.Prime (2^e - 5) := by
  intro e he
  have h := List.all_eq_true.mp ok e he
  simp only [meets, Bool.and_eq_true, decide_eq_true_eq] at h
  exact proper_hit h.2 ((Nat.gcd_le_right _ hd).trans_lt h.1)

theorem all_composite : ∀ e ∈ selected, ¬ Nat.Prime (2^e - 5) :=
  collective (d := pool) (by decide +kernel) all_meet
#print axioms pool_from_circuit
#print axioms all_meet
#print axioms all_composite
end FactorialCircuit
''')
