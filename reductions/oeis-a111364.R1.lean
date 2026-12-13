import OMAStatements.S_oeis_a111364
import Mathlib

/-!
Two complementary formulas for the all-base zero count.
The square-root formula supports a short kernel certificate. A larger base has
at most two digits and contributes precisely when it divides the input.
Count these larger divisors by their small partners, with a strict
inequality to avoid counting the square root twice.
-/

namespace OMA.R_oeis_a111364_R1
open OMA.S_oeis_a111364 Finset

private theorem upper_count {n b : ℕ} (hn : 0 < n) (hb : 2 ≤ b) (big : n.sqrt < b) :
    (Nat.digits b n).count 0 = if b ∣ n then 1 else 0 := by
  have hq : n / b < b := (Nat.div_lt_iff_lt_mul (by omega)).mpr (Nat.sqrt_lt.mp big)
  have hz : (Nat.digits b (n / b)).count 0 = 0 := by
    by_cases h : n / b = 0
    · simp [h]
    · rw [Nat.digits_of_lt _ _ h hq]
      simp [h]
  rw [Nat.digits_eq_cons_digits_div (by omega) hn.ne', List.count_cons, hz]
  simp [Nat.dvd_iff_mod_eq_zero]

private theorem pairs {n : ℕ} (hn : 0 < n) :
    (((Icc 2 (n+1)).filter (fun b => ¬ b ≤ n.sqrt)).filter (fun b => b ∣ n)).card =
    ((Icc 1 n.sqrt).filter (fun d => d ∣ n ∧ n.sqrt < n / d)).card := by
  have hp := Nat.sqrt_pos.mpr hn
  apply card_bij (fun b _ => n / b)
  · intro b h
    simp only [mem_filter, mem_Icc, not_le] at h
    obtain ⟨⟨⟨hb, _⟩, big⟩, dvd⟩ := h
    have small : n / b ≤ n.sqrt := by
      have hh : n < (n.sqrt + 1) * b :=
        lt_of_lt_of_le (Nat.sqrt_lt.mp (Nat.lt_succ_self _))
          (Nat.mul_le_mul_left _ big)
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr hh)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn dvd) (by omega), small⟩,
      Nat.div_dvd_of_dvd dvd, by rwa [Nat.div_div_self dvd hn.ne']⟩
  · intro b hb c hc eq
    have h := congrArg (fun d => n / d) eq
    simpa only [Nat.div_div_self (mem_filter.mp hb).2 hn.ne',
      Nat.div_div_self (mem_filter.mp hc).2 hn.ne'] using h
  · intro d hd
    obtain ⟨_, dvd, big⟩ := mem_filter.mp hd
    refine ⟨n / d, ?_, Nat.div_div_self dvd hn.ne'⟩
    have := Nat.div_le_self n d
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
      not_le_of_gt big⟩, Nat.div_dvd_of_dvd dvd⟩

theorem count_formula (n : ℕ) (hn : 0 < n) :
    z n = (∑ b ∈ Icc 2 n.sqrt, (Nat.digits b n).count 0) +
      ((Icc 1 n.sqrt).filter (fun d => d ∣ n ∧ n.sqrt < n / d)).card := by
  have first : (Icc 2 (n+1)).filter (fun b => b ≤ n.sqrt) = Icc 2 n.sqrt := by
    ext b
    have := Nat.sqrt_le_self n
    simp only [mem_filter, mem_Icc]
    omega
  unfold z
  rw [← sum_filter_add_sum_filter_not _ (fun b => b ≤ n.sqrt), first]
  congr 1
  rw [← pairs hn, Finset.card_eq_sum_ones, sum_filter (fun b : ℕ => b ∣ n)]
  apply sum_congr rfl
  intro b hb
  exact upper_count hn (mem_Icc.mp (mem_filter.mp hb).1).1 (lt_of_not_ge (mem_filter.mp hb).2)

/-- Only the second digit can be an interior zero when the base exceeds
the cube root. The leading digit q determines the base uniquely. -/
private theorem middle {n b : ℕ} (hb : 2 ≤ b) (hc : n < b^3) :
    (Nat.digits b (n/b)).count 0 =
      if b*b ≤ n ∧ n % (b*b) < b then 1 else 0 := by
  have lt : n / b / b < b := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    nlinarith
  have hz : (Nat.digits b (n/b/b)).count 0 = 0 := by
    by_cases h : n/b/b = 0
    · simp [h]
    rw [Nat.digits_of_lt _ _ h lt]
    simp [h]
  by_cases h : b*b ≤ n
  · have hp : n/b ≠ 0 := (Nat.div_pos (by nlinarith : b ≤ n) (by omega)).ne'
    rw [Nat.digits_eq_cons_digits_div hb hp, List.count_cons, hz]
    have hm : n / b % b = 0 ↔ n % (b*b) < b := by
      rw [← Nat.mod_mul_right_div_self, Nat.div_eq_zero_iff_lt (by omega : 0 < b)]
    simp [h,hm]
  · have lt' := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (not_le.mp h)
    by_cases hn : n/b = 0
    · simp [hn, h]
    rw [Nat.digits_of_lt _ _ hn lt']
    simp [hn,h]

private theorem leading_index {n b : ℕ} (hb : 2 ≤ b) (hlo : b*b ≤ n)
    (hr : n % (b*b) < b) : (n / (n / (b*b))).sqrt = b := by
  let q := n / (b*b)
  have hq : 0 < q := Nat.div_pos hlo (by positivity)
  have hlo' : b*b*q ≤ n := Nat.mul_div_le n (b*b)
  have he : n % (b*b) + b*b*q = n := Nat.mod_add_div _ _
  have hi : n < (b+1)*(b+1)*q := by
    nlinarith [Nat.mul_le_mul_left (2*b+1) (show 1 ≤ q from hq)]
  apply Nat.le_antisymm
  · exact Nat.le_of_lt_succ (Nat.sqrt_lt.mpr ((Nat.div_lt_iff_lt_mul hq).mpr hi))
  · exact Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le hq).mpr hlo')

private theorem reindex {n h : ℕ} (hh : 1 ≤ h) (hc : n < (h+1)^3) :
    (((Icc 2 (n+1)).filter (fun b => ¬ b ≤ h)).filter
      (fun b => b*b ≤ n ∧ n % (b*b) < b)).card =
    ((Icc 1 h).filter (fun q =>
      let b := (n/q).sqrt
      h < b ∧ n / (b*b) = q ∧ n % (b*b) < b)).card := by
  apply card_bij (fun b _ => n / (b*b))
  · intro b hb
    obtain ⟨hc₁,hb₁⟩ := mem_filter.mp hb
    obtain ⟨bi,bl⟩ := mem_filter.mp hc₁
    have b2 := (mem_Icc.mp bi).1
    have low := Nat.div_pos hb₁.1 (by positivity)
    have hi : n / (b*b) < h+1 := by
      apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      apply hc.trans_le
      rw [show (h+1)^3 = (h+1)*((h+1)*(h+1)) by ring]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨low, by omega⟩, ?_⟩
    dsimp only
    rw [leading_index b2 hb₁.1 hb₁.2]
    exact ⟨by omega, rfl, hb₁.2⟩
  · intro b hb c he eq
    have inv (d : ℕ) (hd : d ∈ ((Icc 2 (n+1)).filter (fun u => ¬ u ≤ h)).filter
        (fun u => u*u ≤ n ∧ n % (u*u) < u)) : (n / (n / (d*d))).sqrt = d := by
      obtain ⟨a,p,t⟩ := mem_filter.mp hd
      exact leading_index (mem_Icc.mp (mem_filter.mp a).1).1 p t
    exact (inv b hb).symm.trans ((congrArg (fun q => (n/q).sqrt) eq).trans (inv c he))
  · intro q hq
    let b := (n/q).sqrt
    obtain ⟨qi, h'⟩ := mem_filter.mp hq
    change h < b ∧ n / (b*b) = q ∧ n % (b*b) < b at h'
    have hle : b*b ≤ n := (Nat.sqrt_le _).trans (Nat.div_le_self n q)
    have hbn : b ≤ n := by nlinarith
    exact ⟨b, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
      by omega⟩, hle, h'.2.2⟩, h'.2.1⟩

/-- The two scans now have length at most h. Count units by divisors,
interior digits in small bases directly and larger bases by leading digit. -/
theorem cube_formula {n h : ℕ} (hn : 0 < n) (hh : 1 ≤ h) (hl : h ≤ n)
    (hc : n < (h+1)^3) :
    z n + 1 = n.divisors.card +
      (∑ b ∈ Icc 2 h, (Nat.digits b (n/b)).count 0) +
      ((Icc 1 h).filter (fun q =>
        let b := (n/q).sqrt
        h < b ∧ n / (b*b) = q ∧ n % (b*b) < b)).card := by
  have divs : (Icc 2 (n+1)).filter (fun b => b ∣ n) = n.divisors.erase 1 := by
    ext b
    simp only [mem_filter, mem_Icc, mem_erase, Nat.mem_divisors]
    constructor
    · intro h; exact ⟨by omega, h.2, hn.ne'⟩
    · rintro ⟨hb, hd, _⟩
      have := Nat.pos_of_dvd_of_pos hd hn
      have := Nat.le_of_dvd hn hd
      exact ⟨by omega, hd⟩
  have units : (∑ b ∈ Icc 2 (n+1), if b ∣ n then 1 else 0) + 1 = n.divisors.card := by
    have one := Nat.one_mem_divisors.mpr hn.ne'
    have pos := card_pos.mpr (show n.divisors.Nonempty from ⟨1,one⟩)
    rw [← sum_filter, divs, sum_const, smul_eq_mul, mul_one, card_erase_of_mem one]
    omega
  have e : z n = ∑ b ∈ Icc 2 (n+1), ((Nat.digits b (n/b)).count 0 +
      if b ∣ n then 1 else 0) := by
    apply sum_congr rfl
    intro b hb
    rw [Nat.digits_eq_cons_digits_div (mem_Icc.mp hb).1 hn.ne', List.count_cons]
    simp [Nat.dvd_iff_mod_eq_zero]
  have small : (Icc 2 (n+1)).filter (fun b => b ≤ h) = Icc 2 h := by
    ext b; simp only [mem_filter,mem_Icc]; omega
  have big : (∑ b ∈ (Icc 2 (n+1)).filter (fun b => ¬ b ≤ h),
      (Nat.digits b (n/b)).count 0) =
      (((Icc 2 (n+1)).filter (fun b => ¬ b ≤ h)).filter
        (fun b => b*b ≤ n ∧ n % (b*b) < b)).card := by
    rw [card_eq_sum_ones, sum_filter (fun b : ℕ => b*b ≤ n ∧ n % (b*b) < b)]
    apply sum_congr rfl
    intro b hb
    exact middle (mem_Icc.mp (mem_filter.mp hb).1).1
      (hc.trans_le (Nat.pow_le_pow_left (lt_of_not_ge (mem_filter.mp hb).2) _))
  rw [e, sum_add_distrib, ← sum_filter_add_sum_filter_not _ (fun b => b ≤ h), small,
    big, reindex hh hc]
  omega

/-- A finite witness table checked by reduction of natural numbers. -/
def H1 : Prop := ∀ m : ℕ, m ≤ 600 → ∃ n : ℕ, 1 ≤ n ∧ z n = m

/-- The remaining arithmetic search uses the divisor count and two
cube-root length sums. In the last sum b is recovered from the leading digit. -/
def H2 : Prop := ∀ m : ℕ, 600 < m → ∃ n h : ℕ, 1 ≤ h ∧ h^3 ≤ n ∧ n < (h+1)^3 ∧
    n.divisors.card + (∑ b ∈ Icc 2 h, (Nat.digits b (n/b)).count 0) +
      ((Icc 1 h).filter (fun q =>
        let b := (n/q).sqrt
        h < b ∧ n / (b*b) = q ∧ n % (b*b) < b)).card = m + 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a111364.main := by
  intro low high m
  rcases le_or_gt m 600 with hm | hm
  · exact low m hm
  obtain ⟨n,h,hh,lo,hi,he⟩ := high m hm
  have hl : h ≤ n := (Nat.le_self_pow (by decide : 3 ≠ 0) h).trans lo
  have hn := hh.trans hl
  exact ⟨n, hn, Nat.add_right_cancel ((cube_formula hn hh hl hi).trans he)⟩

end OMA.R_oeis_a111364_R1
