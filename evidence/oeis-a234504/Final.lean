module
public import Bitmap
import Coverage
import Divisors
import Witnesses
import Factor

namespace Sun

set_option maxHeartbeats 0
public theorem allComposite : Safe bits :=
  repack (combine allFactors allFermat) (by decide +kernel)

public theorem counterexample :
    ¬ (∀ n : ℕ, 10 < n → ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      4 * Nat.totient k + Nat.totient m = 4 * e ∧ (2 ^ e - 5).Prime) :=
  conclude allComposite allSplits
#print axioms counterexample
end Sun
