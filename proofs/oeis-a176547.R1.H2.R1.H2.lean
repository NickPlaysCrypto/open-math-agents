import OMAReductions.R_oeis_a176547_R1_H2_R1
import Mathlib.FieldTheory.Finite.Basic

namespace OMA.P_oeis_a176547_R1_H2_R1_H2

private def powMod (base exp mod : ℕ) : ℕ :=
  if mod ≤ 1 then 0
  else go base exp 1
where
  go (b e acc : ℕ) : ℕ :=
    if h : e = 0 then acc % mod
    else
      let acc' := if e % 2 = 1 then (acc * b) % mod else acc
      go ((b * b) % mod) (e / 2) acc'
  termination_by e

private lemma go_eq (mod : ℕ) (hmod : 1 < mod) :
    ∀ (e b acc : ℕ), powMod.go mod b e acc = (acc * b ^ e) % mod := by
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro b acc
    unfold powMod.go
    by_cases he : e = 0
    · simp [he]
    · simp only [he, ↓reduceDIte]
      have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he) (by decide)
      rw [ih (e / 2) hlt]
      have hdiv : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      by_cases hodd : e % 2 = 1
      · simp only [hodd, ↓reduceIte]
        rw [Nat.mul_mod (acc * b % mod), Nat.mod_mod,
          Nat.pow_mod (b * b % mod), Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        have hexp : acc * b * (b * b) ^ (e / 2) = acc * b ^ e := by
          calc acc * b * (b * b) ^ (e / 2)
              = acc * (b ^ (2 * (e / 2)) * b) := by
                  rw [← sq, ← pow_mul]; ring
            _ = acc * b ^ (2 * (e / 2) + 1) := by rw [pow_succ]
            _ = acc * b ^ e := by rw [← hodd, ← hdiv]
        rw [hexp]
      · simp only [hodd, ↓reduceIte]
        have heven : e % 2 = 0 := by omega
        rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        have hexp : acc * (b * b) ^ (e / 2) = acc * b ^ e := by
          calc acc * (b * b) ^ (e / 2)
              = acc * b ^ (2 * (e / 2)) := by rw [← sq, ← pow_mul]
            _ = acc * b ^ e := by rw [show 2 * (e / 2) = e by omega]
        rw [hexp]

private lemma powMod_eq {base exp mod : ℕ} (hmod : 1 < mod) :
    powMod base exp mod = base ^ exp % mod := by
  unfold powMod
  rw [if_neg (by omega), go_eq mod hmod, one_mul]

private lemma not_prime_of_fermat_base3 {m : ℕ} (hm : 4 ≤ m)
    (hfail : powMod 3 (m - 1) m ≠ 1) : ¬ m.Prime := by
  intro hp
  have : Fact m.Prime := ⟨hp⟩
  have h3ne0 : (3 : ZMod m) ≠ 0 := by
    intro h0
    have hdvd : m ∣ 3 := (ZMod.natCast_eq_zero_iff 3 m).mp h0
    have hle : m ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hflt : (3 : ZMod m) ^ (m - 1) = 1 := ZMod.pow_card_sub_one_eq_one h3ne0
  have hmod : 3 ^ (m - 1) % m = 1 := by
    have h1 : ((3 ^ (m - 1) : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
      simpa [Nat.cast_pow] using hflt
    have h2 : (3 ^ (m - 1)) ≡ 1 [MOD m] := (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
    simpa [Nat.ModEq, Nat.mod_eq_of_lt (show 1 < m by omega)] using h2
  rw [powMod_eq (by omega)] at hfail
  exact hfail hmod

private lemma not_mersenne_prime_of_check {p : ℕ} (hp3 : 3 ≤ p)
    (h : powMod 3 (mersenne p - 1) (mersenne p) ≠ 1) : ¬ (mersenne p).Prime := by
  have hm4 : 4 ≤ mersenne p := by
    unfold mersenne
    have : 2 ^ 3 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp3
    omega
  exact not_prime_of_fermat_base3 hm4 h

private lemma check_37 : powMod 3 (mersenne 37 - 1) (mersenne 37) ≠ 1 := by decide +kernel
private lemma check_73 : powMod 3 (mersenne 73 - 1) (mersenne 73) ≠ 1 := by decide +kernel
private lemma check_109 : powMod 3 (mersenne 109 - 1) (mersenne 109) ≠ 1 := by decide +kernel
private lemma check_181 : powMod 3 (mersenne 181 - 1) (mersenne 181) ≠ 1 := by decide +kernel
private lemma check_397 : powMod 3 (mersenne 397 - 1) (mersenne 397) ≠ 1 := by decide +kernel
private lemma check_433 : powMod 3 (mersenne 433 - 1) (mersenne 433) ≠ 1 := by decide +kernel
private lemma check_541 : powMod 3 (mersenne 541 - 1) (mersenne 541) ≠ 1 := by decide +kernel
private lemma check_577 : powMod 3 (mersenne 577 - 1) (mersenne 577) ≠ 1 := by decide +kernel
private lemma check_613 : powMod 3 (mersenne 613 - 1) (mersenne 613) ≠ 1 := by decide +kernel
private lemma check_757 : powMod 3 (mersenne 757 - 1) (mersenne 757) ≠ 1 := by decide +kernel
private lemma check_829 : powMod 3 (mersenne 829 - 1) (mersenne 829) ≠ 1 := by decide +kernel
private lemma check_937 : powMod 3 (mersenne 937 - 1) (mersenne 937) ≠ 1 := by decide +kernel

private def smallDivs : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31]

private def twelvePrimes : List ℕ := [37, 73, 109, 181, 397, 433, 541, 577, 613, 757, 829, 937]

private lemma mem_twelvePrimes_of_le_1000 {p : ℕ} (hle : p ≤ 1000) (hp : p.Prime)
    (hmod : p % 36 = 1) : p ∈ twelvePrimes := by
  have hk : ∃ k : Fin 28, p = 36 * k.val + 1 := ⟨⟨p / 36, by omega⟩, by dsimp; omega⟩
  obtain ⟨k, rfl⟩ := hk
  have hall : ∀ j : Fin 28,
      j.val = 0 ∨ (36 * j.val + 1) ∈ twelvePrimes ∨
        smallDivs.any (fun d => decide (2 ≤ d) && decide (d < 36 * j.val + 1) &&
          decide ((36 * j.val + 1) % d = 0)) = true := by
    decide +kernel
  rcases hall k with h0 | hmem | hcomp
  · exfalso; rw [h0] at hp; exact Nat.not_prime_one (by simpa using hp)
  · exact hmem
  · exfalso
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcomp
    obtain ⟨d, _, ⟨hd2, hdlt⟩, hdmod⟩ := hcomp
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdmod) with h1 | hself <;> omega

theorem main_proof : OMA.R_oeis_a176547_R1_H2_R1.H2 := by
  intro p hle hp hmod hm
  exfalso
  have hmem := mem_twelvePrimes_of_le_1000 hle hp hmod
  simp only [twelvePrimes, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_mersenne_prime_of_check (by decide) check_37 hm
  · exact not_mersenne_prime_of_check (by decide) check_73 hm
  · exact not_mersenne_prime_of_check (by decide) check_109 hm
  · exact not_mersenne_prime_of_check (by decide) check_181 hm
  · exact not_mersenne_prime_of_check (by decide) check_397 hm
  · exact not_mersenne_prime_of_check (by decide) check_433 hm
  · exact not_mersenne_prime_of_check (by decide) check_541 hm
  · exact not_mersenne_prime_of_check (by decide) check_577 hm
  · exact not_mersenne_prime_of_check (by decide) check_613 hm
  · exact not_mersenne_prime_of_check (by decide) check_757 hm
  · exact not_mersenne_prime_of_check (by decide) check_829 hm
  · exact not_mersenne_prime_of_check (by decide) check_937 hm

end OMA.P_oeis_a176547_R1_H2_R1_H2

theorem OMA.solution : OMA.R_oeis_a176547_R1_H2_R1.H2 :=
  OMA.P_oeis_a176547_R1_H2_R1_H2.main_proof
