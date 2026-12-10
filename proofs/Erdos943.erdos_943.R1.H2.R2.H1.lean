import OMAReductions.R_Erdos943_erdos_943_R1_H2_R2
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.Nat.Choose.Sum

namespace OMA.P_Erdos943_erdos_943_R1_H2_R2_H1

open Finset
open scoped Classical

private def R2 (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
    fun p => p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)

private lemma mem_R2_iff {n : ℕ} {a b : ℤ} :
    (a, b) ∈ R2 n ↔ a ^ 2 + b ^ 2 = (n : ℤ) := by
  simp only [R2, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_iff_right_iff_imp]
  intro h
  have ha : a ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg b]
  have hb : b ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg a]
  have ha_abs : |a| ≤ (n : ℤ) := by
    by_contra hlt
    push Not at hlt
    have h1 : (n : ℤ) + 1 ≤ |a| := by omega
    have h2 : ((n : ℤ) + 1) ^ 2 ≤ |a| ^ 2 := by nlinarith [abs_nonneg a]
    rw [sq_abs] at h2
    nlinarith
  have hb_abs : |b| ≤ (n : ℤ) := by
    by_contra hlt
    push Not at hlt
    have h1 : (n : ℤ) + 1 ≤ |b| := by omega
    have h2 : ((n : ℤ) + 1) ^ 2 ≤ |b| ^ 2 := by nlinarith [abs_nonneg b]
    rw [sq_abs] at h2
    nlinarith
  exact ⟨abs_le.mp ha_abs, abs_le.mp hb_abs⟩

private lemma int_sq_le_one {x : ℤ} (h : x ^ 2 ≤ 1) : x = -1 ∨ x = 0 ∨ x = 1 := by
  by_contra hne
  have hge : 2 ≤ |x| := by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]; omega
    · rw [abs_of_neg hx]; omega
  have h4 : 4 ≤ |x| ^ 2 := by nlinarith
  rw [sq_abs] at h4
  omega

private lemma norm_gaussian (z : GaussianInt) : z.norm = z.re ^ 2 + z.im ^ 2 := by
  simp [Zsqrtd.norm]
  ring

private lemma norm_nonneg_gaussian (z : GaussianInt) : 0 ≤ z.norm := by
  rw [norm_gaussian]
  positivity

private lemma norm_pow_gaussian (z : GaussianInt) (k : ℕ) : (z ^ k).norm = z.norm ^ k := by
  induction k with
  | zero => simp [Zsqrtd.norm]
  | succ k ih => rw [pow_succ, pow_succ, Zsqrtd.norm_mul, ih]

private lemma norm_eq_one_of_isUnit {z : GaussianInt} (hu : IsUnit z) : z.norm = 1 := by
  obtain ⟨u, rfl⟩ := hu
  have h1 : (u : GaussianInt).norm * ((u⁻¹ : GaussianIntˣ) : GaussianInt).norm = 1 := by
    rw [← Zsqrtd.norm_mul]
    simp
  have hnn1 := norm_nonneg_gaussian (u : GaussianInt)
  have hnn2 := norm_nonneg_gaussian ((u⁻¹ : GaussianIntˣ) : GaussianInt)
  have hpos2 : 1 ≤ ((u⁻¹ : GaussianIntˣ) : GaussianInt).norm := by
    by_contra hlt
    have hz : ((u⁻¹ : GaussianIntˣ) : GaussianInt).norm = 0 := by omega
    rw [hz, mul_zero] at h1
    omega
  nlinarith

private lemma mul_star_eq_norm (z : GaussianInt) : z * star z = (z.norm : GaussianInt) := by
  ext
  · simp [Zsqrtd.norm]
  · simp [Zsqrtd.norm]; ring

private lemma isUnit_of_norm_eq_one {z : GaussianInt} (h : z.norm = 1) : IsUnit z := by
  rw [isUnit_iff_exists_inv]
  refine ⟨star z, ?_⟩
  rw [mul_star_eq_norm, h]
  simp

private def unitList : List GaussianInt :=
  [⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩]

private lemma unit_mem_unitList {u : GaussianInt} (hu : IsUnit u) : u ∈ unitList := by
  have h1 : u.re ^ 2 + u.im ^ 2 = 1 := by
    rw [← norm_gaussian]
    exact norm_eq_one_of_isUnit hu
  have hre : u.re = -1 ∨ u.re = 0 ∨ u.re = 1 :=
    int_sq_le_one (by nlinarith [sq_nonneg u.im])
  have him : u.im = -1 ∨ u.im = 0 ∨ u.im = 1 :=
    int_sq_le_one (by nlinarith [sq_nonneg u.re])
  rcases hre with h | h | h <;> rcases him with h' | h' | h'
  · rw [h, h'] at h1; norm_num at h1
  · simp [unitList, Zsqrtd.ext_iff, h, h']
  · rw [h, h'] at h1; norm_num at h1
  · simp [unitList, Zsqrtd.ext_iff, h, h']
  · rw [h, h'] at h1; norm_num at h1
  · simp [unitList, Zsqrtd.ext_iff, h, h']
  · rw [h, h'] at h1; norm_num at h1
  · simp [unitList, Zsqrtd.ext_iff, h, h']
  · rw [h, h'] at h1; norm_num at h1

private lemma dvd_norm_of_gaussian (z : GaussianInt) : z ∣ (z.norm : GaussianInt) :=
  ⟨star z, (mul_star_eq_norm z).symm⟩

private lemma isCoprime_natCast {a b : ℕ} (hcop : Nat.Coprime a b) :
    IsCoprime (a : GaussianInt) (b : GaussianInt) := by
  have h1 : (Nat.gcd a b : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b :=
    Nat.gcd_eq_gcd_ab a b
  rw [hcop.gcd_eq_one] at h1
  refine ⟨(Nat.gcdA a b : GaussianInt), (Nat.gcdB a b : GaussianInt), ?_⟩
  have h2 := congrArg (Int.cast (R := GaussianInt)) h1.symm
  push_cast at h2
  linear_combination h2

private lemma card_R2_mul_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b) :
    (R2 (a * b)).card ≤ (R2 a).card * (R2 b).card := by
  rw [← Finset.card_product]
  have hsub : R2 (a * b) ⊆
      (R2 a ×ˢ R2 b).image (fun pq =>
        let z : GaussianInt := (⟨pq.1.1, pq.1.2⟩ : GaussianInt) * (⟨pq.2.1, pq.2.2⟩ : GaussianInt)
        (z.re, z.im)) := by
    intro p hp
    rw [mem_R2_iff] at hp
    let z : GaussianInt := ⟨p.1, p.2⟩
    have hzn : z.norm = ((a * b : ℕ) : ℤ) := by
      rw [norm_gaussian]; exact_mod_cast hp
    have hzdvd : z ∣ (a : GaussianInt) * (b : GaussianInt) := by
      have h := dvd_norm_of_gaussian z
      rw [hzn] at h
      simpa [Nat.cast_mul] using h
    have hcop_ab : IsCoprime (a : GaussianInt) (b : GaussianInt) := isCoprime_natCast hcop
    let u : GaussianInt := EuclideanDomain.gcd z (a : GaussianInt)
    let v : GaussianInt := EuclideanDomain.gcd z (b : GaussianInt)
    have huz : u ∣ z := EuclideanDomain.gcd_dvd_left z (a : GaussianInt)
    have hua : u ∣ (a : GaussianInt) := EuclideanDomain.gcd_dvd_right z (a : GaussianInt)
    have hvz : v ∣ z := EuclideanDomain.gcd_dvd_left z (b : GaussianInt)
    have hvb : v ∣ (b : GaussianInt) := EuclideanDomain.gcd_dvd_right z (b : GaussianInt)
    have hcop_uv : IsCoprime u v := by
      obtain ⟨s, t, hst⟩ := hcop_ab
      obtain ⟨c, hc⟩ := hua
      obtain ⟨d, hd⟩ := hvb
      refine ⟨s * c, t * d, ?_⟩
      calc s * c * u + t * d * v = s * (u * c) + t * (v * d) := by ring
        _ = s * (a : GaussianInt) + t * (b : GaussianInt) := by rw [← hc, ← hd]
        _ = 1 := hst
    have huvz : u * v ∣ z := hcop_uv.mul_dvd huz hvz
    have hz_dvd_uv : z ∣ u * v := by
      have hu0 : u ≠ 0 := by
        intro hu0
        rw [hu0, zero_dvd_iff] at hua
        have : (a : ℤ) = 0 := by simpa using congrArg Zsqrtd.re hua
        omega
      obtain ⟨z', hz'⟩ := huz
      obtain ⟨a', ha'⟩ := hua
      have hcop_za : IsCoprime z' a' := by
        refine ⟨EuclideanDomain.gcdA z (a : GaussianInt),
          EuclideanDomain.gcdB z (a : GaussianInt), ?_⟩
        have hst : u = z * EuclideanDomain.gcdA z (a : GaussianInt) +
            (a : GaussianInt) * EuclideanDomain.gcdB z (a : GaussianInt) :=
          EuclideanDomain.gcd_eq_gcd_ab z (a : GaussianInt)
        apply mul_left_cancel₀ hu0
        calc u * (EuclideanDomain.gcdA z (a : GaussianInt) * z' +
              EuclideanDomain.gcdB z (a : GaussianInt) * a')
            = (u * z') * EuclideanDomain.gcdA z (a : GaussianInt) +
              (u * a') * EuclideanDomain.gcdB z (a : GaussianInt) := by ring
          _ = z * EuclideanDomain.gcdA z (a : GaussianInt) +
              (a : GaussianInt) * EuclideanDomain.gcdB z (a : GaussianInt) := by rw [← hz', ← ha']
          _ = u := hst.symm
          _ = u * 1 := by ring
      have hz'dvd : z' ∣ a' * (b : GaussianInt) := by
        obtain ⟨w, hw⟩ := hzdvd
        refine ⟨w, ?_⟩
        apply mul_left_cancel₀ hu0
        calc u * (a' * (b : GaussianInt))
            = (u * a') * (b : GaussianInt) := by ring
          _ = (a : GaussianInt) * (b : GaussianInt) := by rw [← ha']
          _ = z * w := hw
          _ = (u * z') * w := by rw [hz']
          _ = u * (z' * w) := by ring
      have hz'b : z' ∣ (b : GaussianInt) := hcop_za.dvd_of_dvd_mul_left hz'dvd
      have hz'z : z' ∣ z := ⟨u, by rw [hz', mul_comm]⟩
      have hz'v : z' ∣ v := EuclideanDomain.dvd_gcd hz'z hz'b
      obtain ⟨q, hq⟩ := hz'v
      exact ⟨q, by rw [hq, hz']; ring⟩
    obtain ⟨w, hw⟩ := huvz
    have hw_unit : IsUnit w := by
      obtain ⟨w', hw'⟩ := hz_dvd_uv
      have hz0 : z ≠ 0 := by
        intro hz0
        rw [hz0] at hzn
        simp [Zsqrtd.norm] at hzn
        omega
      have hww' : w * w' = 1 := by
        apply mul_left_cancel₀ hz0
        calc z * (w * w') = (z * w') * w := by ring
          _ = (u * v) * w := by rw [← hw']
          _ = z := hw.symm
          _ = z * 1 := by ring
      exact isUnit_iff_exists_inv.mpr ⟨w', hww'⟩
    let u' : GaussianInt := u * w
    have hzu'v : z = u' * v := by dsimp [u']; rw [hw]; ring
    have hu'n : u'.norm = (a : ℤ) := by
      have hprod : u'.norm * v.norm = (a : ℤ) * (b : ℤ) := by
        rw [← Zsqrtd.norm_mul, ← hzu'v, hzn]; push_cast; rfl
      have hdiva : u'.norm ∣ (a : ℤ) ^ 2 := by
        have h1 : u' ∣ (a : GaussianInt) := by
          obtain ⟨c, hc⟩ := hua
          obtain ⟨w_inv, hw_inv⟩ := hw_unit.exists_right_inv
          refine ⟨w_inv * c, ?_⟩
          calc (a : GaussianInt) = u * c := hc
            _ = u * (w * w_inv) * c := by rw [hw_inv, mul_one]
            _ = (u * w) * (w_inv * c) := by ring
        obtain ⟨c, hc⟩ := h1
        refine ⟨c.norm, ?_⟩
        have h := congrArg Zsqrtd.norm hc
        rw [Zsqrtd.norm_mul] at h
        have ha_norm : ((a : GaussianInt)).norm = (a : ℤ) ^ 2 := by simp [Zsqrtd.norm]; ring
        rw [ha_norm] at h
        exact h
      have hdivb : v.norm ∣ (b : ℤ) ^ 2 := by
        obtain ⟨c, hc⟩ := hvb
        refine ⟨c.norm, ?_⟩
        have h := congrArg Zsqrtd.norm hc
        rw [Zsqrtd.norm_mul] at h
        have hb_norm : ((b : GaussianInt)).norm = (b : ℤ) ^ 2 := by simp [Zsqrtd.norm]; ring
        rw [hb_norm] at h
        exact h
      have hu'_nn := norm_nonneg_gaussian u'
      have hv_nn := norm_nonneg_gaussian v
      have hu'_nat : u'.norm.natAbs ∣ a ^ 2 := by
        have h := Int.natAbs_dvd_natAbs.mpr hdiva
        simpa using h
      have hv_nat : v.norm.natAbs ∣ b ^ 2 := by
        have h := Int.natAbs_dvd_natAbs.mpr hdivb
        simpa using h
      have hprod_nat : u'.norm.natAbs * v.norm.natAbs = a * b := by
        have h := congrArg Int.natAbs hprod
        rw [Int.natAbs_mul, Int.natAbs_mul] at h
        simpa using h
      have hcop1 : Nat.Coprime u'.norm.natAbs b :=
        (hcop.pow_left 2).coprime_dvd_left hu'_nat
      have hcop2 : Nat.Coprime v.norm.natAbs a :=
        (hcop.symm.pow_left 2).coprime_dvd_left hv_nat
      have h1 : u'.norm.natAbs ∣ a := hcop1.dvd_of_dvd_mul_right ⟨v.norm.natAbs, hprod_nat.symm⟩
      have h2 : a ∣ u'.norm.natAbs := hcop2.symm.dvd_of_dvd_mul_right ⟨b, hprod_nat⟩
      have heq : u'.norm.natAbs = a := Nat.dvd_antisymm h1 h2
      omega
    have hvn : v.norm = (b : ℤ) := by
      have hprod : u'.norm * v.norm = (a : ℤ) * (b : ℤ) := by
        rw [← Zsqrtd.norm_mul, ← hzu'v, hzn]; push_cast; rfl
      rw [hu'n] at hprod
      have ha0 : (a : ℤ) ≠ 0 := by omega
      exact mul_left_cancel₀ ha0 hprod
    rw [Finset.mem_image]
    refine ⟨((u'.re, u'.im), (v.re, v.im)), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [mem_R2_iff, ← norm_gaussian]; exact hu'n
    · rw [mem_R2_iff, ← norm_gaussian]; exact hvn
    · dsimp only
      have : (⟨u'.re, u'.im⟩ : GaussianInt) * (⟨v.re, v.im⟩ : GaussianInt) = z := hzu'v.symm
      rw [this]
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

private lemma dvd_prime_pow_gaussian {π : GaussianInt} (hπ : Prime π) :
    ∀ (e : ℕ) (z : GaussianInt), z ∣ π ^ e → ∃ i ≤ e, Associated z (π ^ i) := by
  intro e
  induction e with
  | zero =>
    intro z hz
    rw [pow_zero] at hz
    exact ⟨0, le_rfl, associated_one_iff_isUnit.mpr (isUnit_of_dvd_one hz)⟩
  | succ e ih =>
    intro z hz
    by_cases hdiv : π ∣ z
    · obtain ⟨z', rfl⟩ := hdiv
      have hz' : z' ∣ π ^ e := by
        obtain ⟨q, hq⟩ := hz
        refine ⟨q, ?_⟩
        apply mul_left_cancel₀ hπ.ne_zero
        calc π * (π ^ e) = π ^ (e + 1) := by rw [pow_succ']
          _ = (π * z') * q := hq
          _ = π * (z' * q) := by ring
      obtain ⟨i, hi, hass⟩ := ih z' hz'
      refine ⟨i + 1, by omega, ?_⟩
      rw [pow_succ']
      exact hass.mul_left π
    · have hcop : IsCoprime π z := hπ.irreducible.coprime_iff_not_dvd.mpr hdiv
      have hz_dvd : z ∣ π ^ e := by
        rw [pow_succ'] at hz
        exact hcop.symm.dvd_of_dvd_mul_left hz
      obtain ⟨i, hi, hass⟩ := ih z hz_dvd
      exact ⟨i, by omega, hass⟩

private lemma dvd_two_prime_pows_gaussian {π ρ : GaussianInt} (hπ : Prime π) (hρ : Prime ρ) :
    ∀ (e₁ e₂ : ℕ) (z : GaussianInt), z ∣ π ^ e₁ * ρ ^ e₂ →
      ∃ i j : ℕ, i ≤ e₁ ∧ j ≤ e₂ ∧ Associated z (π ^ i * ρ ^ j) := by
  intro e₁
  induction e₁ with
  | zero =>
    intro e₂ z hz
    rw [pow_zero, one_mul] at hz
    obtain ⟨j, hj, hass⟩ := dvd_prime_pow_gaussian hρ e₂ z hz
    exact ⟨0, j, le_rfl, hj, by simpa using hass⟩
  | succ e₁ ih =>
    intro e₂ z hz
    by_cases hdiv : π ∣ z
    · obtain ⟨z', rfl⟩ := hdiv
      have hz' : z' ∣ π ^ e₁ * ρ ^ e₂ := by
        obtain ⟨q, hq⟩ := hz
        refine ⟨q, ?_⟩
        apply mul_left_cancel₀ hπ.ne_zero
        calc π * (π ^ e₁ * ρ ^ e₂) = π ^ (e₁ + 1) * ρ ^ e₂ := by rw [pow_succ']; ring
          _ = (π * z') * q := hq
          _ = π * (z' * q) := by ring
      obtain ⟨i, j, hi, hj, hass⟩ := ih e₂ z' hz'
      refine ⟨i + 1, j, by omega, hj, ?_⟩
      rw [pow_succ', mul_assoc]
      exact hass.mul_left π
    · have hcop : IsCoprime π z := hπ.irreducible.coprime_iff_not_dvd.mpr hdiv
      have hz' : z ∣ π ^ e₁ * ρ ^ e₂ := by
        have h : z ∣ π * (π ^ e₁ * ρ ^ e₂) := by
          simpa only [pow_succ', mul_assoc] using hz
        exact hcop.symm.dvd_of_dvd_mul_left h
      obtain ⟨i, j, hi, hj, hass⟩ := ih e₂ z hz'
      exact ⟨i, j, by omega, hj, hass⟩

private lemma irreducible_to_prime {π : GaussianInt} (hπ : Irreducible π) : Prime π := by
  refine ⟨hπ.ne_zero, hπ.not_isUnit, fun a b hab => ?_⟩
  by_cases hpa : π ∣ a
  · exact Or.inl hpa
  · right
    have hcop : IsCoprime π a := by
      let g := EuclideanDomain.gcd π a
      have hgπ : g ∣ π := EuclideanDomain.gcd_dvd_left π a
      have hga : g ∣ a := EuclideanDomain.gcd_dvd_right π a
      obtain ⟨q, hq⟩ := hgπ
      rcases hπ.isUnit_or_isUnit hq with hgu | hqu
      · obtain ⟨gi, hgi⟩ := hgu.exists_right_inv
        refine ⟨EuclideanDomain.gcdA π a * gi, EuclideanDomain.gcdB π a * gi, ?_⟩
        have hst := EuclideanDomain.gcd_eq_gcd_ab π a
        calc EuclideanDomain.gcdA π a * gi * π + EuclideanDomain.gcdB π a * gi * a
            = (π * EuclideanDomain.gcdA π a + a * EuclideanDomain.gcdB π a) * gi := by ring
          _ = g * gi := by rw [← hst]
          _ = 1 := hgi
      · exfalso
        obtain ⟨qi, hqi⟩ := hqu.exists_right_inv
        apply hpa
        obtain ⟨c, hc⟩ := hga
        refine ⟨qi * c, ?_⟩
        calc a = g * c := hc
          _ = g * (q * qi) * c := by rw [hqi, mul_one]
          _ = (g * q) * (qi * c) := by ring
          _ = π * (qi * c) := by rw [← hq]
    exact hcop.dvd_of_dvd_mul_left hab

private lemma prime_of_norm_prime {π : GaussianInt} {p : ℕ} (hp : p.Prime)
    (hnorm : π.norm = (p : ℤ)) : Prime π := by
  apply irreducible_to_prime
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have := norm_eq_one_of_isUnit hu
    have := hp.two_le
    omega
  · have hmul : a.norm * b.norm = (p : ℤ) := by
      rw [← Zsqrtd.norm_mul, ← hab, hnorm]
    have ha_nn := norm_nonneg_gaussian a
    have hb_nn := norm_nonneg_gaussian b
    have hnat : a.norm.natAbs * b.norm.natAbs = p := by
      have h := congrArg Int.natAbs hmul
      rw [Int.natAbs_mul] at h
      simpa using h
    rcases hp.eq_one_or_self_of_dvd a.norm.natAbs ⟨b.norm.natAbs, hnat.symm⟩ with h1 | hs
    · left; exact isUnit_of_norm_eq_one (by omega)
    · right
      have hb1 : b.norm.natAbs = 1 := by
        rw [hs] at hnat
        have hppos : 0 < p := hp.pos
        nlinarith
      exact isUnit_of_norm_eq_one (by omega)

private lemma card_R2_prime_pow_le {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (R2 (p ^ e)).card ≤ 4 * (e + 1) := by
  by_cases hirr : Irreducible (p : GaussianInt)
  · have hprime : Prime (p : GaussianInt) := irreducible_to_prime hirr
    have hsub : R2 (p ^ e) ⊆
        (unitList.toFinset ×ˢ Finset.range (e + 1)).image (fun ui =>
          let z : GaussianInt := ui.1 * (p : GaussianInt) ^ ui.2
          (z.re, z.im)) := by
      intro x hx
      rw [mem_R2_iff] at hx
      let z : GaussianInt := ⟨x.1, x.2⟩
      have hzn : z.norm = ((p ^ e : ℕ) : ℤ) := by rw [norm_gaussian]; exact_mod_cast hx
      have hzdvd : z ∣ (p : GaussianInt) ^ e := by
        have h := dvd_norm_of_gaussian z
        rw [hzn] at h
        simpa [Nat.cast_pow] using h
      obtain ⟨i, hi, u, hu⟩ := dvd_prime_pow_gaussian hprime e z hzdvd
      have hu_mem : ((u⁻¹ : GaussianIntˣ) : GaussianInt) ∈ unitList :=
        unit_mem_unitList (Units.isUnit _)
      have hz_eq : ((u⁻¹ : GaussianIntˣ) : GaussianInt) * (p : GaussianInt) ^ i = z := by
        calc ((u⁻¹ : GaussianIntˣ) : GaussianInt) * (p : GaussianInt) ^ i
            = ((u⁻¹ : GaussianIntˣ) : GaussianInt) * (z * (u : GaussianInt)) := by rw [hu]
          _ = z * ((u : GaussianInt) * ((u⁻¹ : GaussianIntˣ) : GaussianInt)) := by ring
          _ = z := by simp
      rw [Finset.mem_image]
      exact ⟨(((u⁻¹ : GaussianIntˣ) : GaussianInt), i),
        Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hu_mem, Finset.mem_range.mpr (by omega)⟩,
        by dsimp only; rw [hz_eq]⟩
    calc (R2 (p ^ e)).card
        ≤ ((unitList.toFinset ×ˢ Finset.range (e + 1)).image _).card := Finset.card_le_card hsub
      _ ≤ (unitList.toFinset ×ˢ Finset.range (e + 1)).card := Finset.card_image_le
      _ = unitList.toFinset.card * (e + 1) := by rw [Finset.card_product, Finset.card_range]
      _ ≤ 4 * (e + 1) := Nat.mul_le_mul_right _ (le_trans (List.toFinset_card_le _) (by decide))
  · have hnotu : ¬ IsUnit (p : GaussianInt) := by
      intro hu
      have h1 := norm_eq_one_of_isUnit hu
      have hpnorm : ((p : GaussianInt)).norm = (p : ℤ) ^ 2 := by simp [Zsqrtd.norm]; ring
      rw [hpnorm] at h1
      have := hp.two_le
      nlinarith
    have hfac : ∃ π ρ : GaussianInt, (p : GaussianInt) = π * ρ ∧ ¬ IsUnit π ∧ ¬ IsUnit ρ := by
      rw [irreducible_iff] at hirr
      push Not at hirr
      exact hirr hnotu
    obtain ⟨π, ρ, hpr, hπnu, hρnu⟩ := hfac
    have hmul : π.norm * ρ.norm = (p : ℤ) ^ 2 := by
      rw [← Zsqrtd.norm_mul, ← hpr]
      simp [Zsqrtd.norm]; ring
    have hπnn := norm_nonneg_gaussian π
    have hρnn := norm_nonneg_gaussian ρ
    have hπgt1 : 1 < π.norm := by
      by_contra hle
      have h01 : π.norm = 0 ∨ π.norm = 1 := by omega
      rcases h01 with h0 | h1
      · rw [h0, zero_mul] at hmul; have := hp.pos; nlinarith
      · exact hπnu (isUnit_of_norm_eq_one h1)
    have hρgt1 : 1 < ρ.norm := by
      by_contra hle
      have h01 : ρ.norm = 0 ∨ ρ.norm = 1 := by omega
      rcases h01 with h0 | h1
      · rw [h0, mul_zero] at hmul; have := hp.pos; nlinarith
      · exact hρnu (isUnit_of_norm_eq_one h1)
    have hπn : π.norm = (p : ℤ) := by
      have hnat : π.norm.natAbs * ρ.norm.natAbs = p ^ 2 := by
        rw [← Int.natAbs_mul, hmul, Int.natAbs_pow]
        simp
      obtain ⟨j, hj, hπj⟩ := (Nat.dvd_prime_pow hp).mp ⟨ρ.norm.natAbs, hnat.symm⟩
      interval_cases j
      · simp at hπj; omega
      · simp at hπj; omega
      · rw [hπj] at hnat
        have hp2 : 0 < p ^ 2 := pow_pos hp.pos 2
        have : ρ.norm.natAbs = 1 := by nlinarith
        omega
    have hρn : ρ.norm = (p : ℤ) := by
      rw [hπn] at hmul
      have hp0 : (p : ℤ) ≠ 0 := by have := hp.pos; omega
      nlinarith
    have hπp : Prime π := prime_of_norm_prime hp hπn
    have hρp : Prime ρ := prime_of_norm_prime hp hρn
    have hsub : R2 (p ^ e) ⊆
        (unitList.toFinset ×ˢ Finset.range (e + 1)).image (fun ui =>
          let z : GaussianInt := ui.1 * π ^ ui.2 * ρ ^ (e - ui.2)
          (z.re, z.im)) := by
      intro x hx
      rw [mem_R2_iff] at hx
      let z : GaussianInt := ⟨x.1, x.2⟩
      have hzn : z.norm = ((p ^ e : ℕ) : ℤ) := by rw [norm_gaussian]; exact_mod_cast hx
      have hzdvd : z ∣ π ^ e * ρ ^ e := by
        have h := dvd_norm_of_gaussian z
        rw [hzn] at h
        have hp_eq : (((p ^ e : ℕ) : ℤ) : GaussianInt) = π ^ e * ρ ^ e := by
          rw [← mul_pow, ← hpr]; push_cast; rfl
        rwa [hp_eq] at h
      obtain ⟨i, j, hi, hj, u, hu⟩ := dvd_two_prime_pows_gaussian hπp hρp e e z hzdvd
      have hnorm_ij : (p : ℤ) ^ (i + j) = (p : ℤ) ^ e := by
        have h := congrArg Zsqrtd.norm hu
        rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, norm_pow_gaussian, norm_pow_gaussian,
          hπn, hρn, norm_eq_one_of_isUnit (Units.isUnit u), mul_one, hzn, ← pow_add] at h
        push_cast at h
        exact h.symm
      have hij : i + j = e := by
        have hnat : p ^ (i + j) = p ^ e := by exact_mod_cast hnorm_ij
        exact Nat.pow_right_injective hp.two_le hnat
      have hj_eq : j = e - i := by omega
      have hu_mem : ((u⁻¹ : GaussianIntˣ) : GaussianInt) ∈ unitList :=
        unit_mem_unitList (Units.isUnit _)
      have hz_eq : ((u⁻¹ : GaussianIntˣ) : GaussianInt) * π ^ i * ρ ^ (e - i) = z := by
        calc ((u⁻¹ : GaussianIntˣ) : GaussianInt) * π ^ i * ρ ^ (e - i)
            = ((u⁻¹ : GaussianIntˣ) : GaussianInt) * (π ^ i * ρ ^ j) := by rw [hj_eq]; ring
          _ = ((u⁻¹ : GaussianIntˣ) : GaussianInt) * (z * (u : GaussianInt)) := by rw [hu]
          _ = z * ((u : GaussianInt) * ((u⁻¹ : GaussianIntˣ) : GaussianInt)) := by ring
          _ = z := by simp
      rw [Finset.mem_image]
      exact ⟨(((u⁻¹ : GaussianIntˣ) : GaussianInt), i),
        Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hu_mem, Finset.mem_range.mpr (by omega)⟩,
        by dsimp only; rw [hz_eq]⟩
    calc (R2 (p ^ e)).card
        ≤ ((unitList.toFinset ×ˢ Finset.range (e + 1)).image _).card := Finset.card_le_card hsub
      _ ≤ (unitList.toFinset ×ˢ Finset.range (e + 1)).card := Finset.card_image_le
      _ = unitList.toFinset.card * (e + 1) := by rw [Finset.card_product, Finset.card_range]
      _ ≤ 4 * (e + 1) := Nat.mul_le_mul_right _ (le_trans (List.toFinset_card_le _) (by decide))

private lemma exists_prime_pow_split {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, n ≠ 0 → ∃ e m : ℕ, ¬ p ∣ m ∧ n = p ^ e * m := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hd : p ∣ n
    · obtain ⟨k, rfl⟩ := hd
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (by intro h; simp [h] at hn)
      have hlt : k < p * k := by have := hp.two_le; nlinarith only [hk1, this]
      obtain ⟨e, m, hnm, hkm⟩ := ih k hlt (by omega)
      exact ⟨e + 1, m, hnm, by rw [hkm, pow_succ']; ring⟩
    · exact ⟨0, n, hd, by simp⟩

private lemma exists_exp_bound (m : ℕ) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ e : ℕ, (4 * (e + 1)) ^ m ≤ B * 2 ^ e := by
  refine ⟨max (4 ^ m * (2 ^ m * Nat.factorial m)) (4 ^ m * (2 * m + 1) ^ m), ?_, ?_⟩
  · have h1 : 1 ≤ 4 ^ m * (2 * m + 1) ^ m := Nat.succ_le_of_lt (by positivity)
    exact le_trans h1 (le_max_right _ _)
  · intro e
    rw [mul_pow]
    by_cases hsmall : e ≤ 2 * m
    · have h1 : (e + 1) ^ m ≤ (2 * m + 1) ^ m := Nat.pow_le_pow_left (by omega) m
      have h2 : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by decide)
      have h3 : 4 ^ m * (2 * m + 1) ^ m ≤
          max (4 ^ m * (2 ^ m * Nat.factorial m)) (4 ^ m * (2 * m + 1) ^ m) :=
        le_max_right _ _
      calc 4 ^ m * (e + 1) ^ m
          ≤ 4 ^ m * (2 * m + 1) ^ m := Nat.mul_le_mul_left _ h1
        _ ≤ max _ _ * 1 := by rw [mul_one]; exact h3
        _ ≤ max _ _ * 2 ^ e := Nat.mul_le_mul_left _ h2
    · have hge : 2 * m + 1 ≤ e := by omega
      have hchoose_le : Nat.choose e m ≤ 2 ^ e := by
        rw [← Nat.sum_range_choose e]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      have hdesc : (e - m) ^ m ≤ Nat.descFactorial e m := by
        rw [Nat.descFactorial_eq_prod_range]
        calc (e - m) ^ m = ∏ _i ∈ Finset.range m, (e - m) := by rw [Finset.prod_const, Finset.card_range]
          _ ≤ ∏ i ∈ Finset.range m, (e - i) := by
              refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => ?_)
              rw [Finset.mem_range] at hi; omega
      have hdesc_eq : Nat.descFactorial e m = Nat.factorial m * Nat.choose e m := by
        rw [Nat.choose_eq_descFactorial_div_factorial]
        exact (Nat.mul_div_cancel' (Nat.factorial_dvd_descFactorial e m)).symm
      have he_le : e + 1 ≤ 2 * (e - m) := by omega
      have hpow : (e + 1) ^ m ≤ 2 ^ m * Nat.factorial m * 2 ^ e := by
        calc (e + 1) ^ m ≤ (2 * (e - m)) ^ m := Nat.pow_le_pow_left he_le m
          _ = 2 ^ m * (e - m) ^ m := by rw [mul_pow]
          _ ≤ 2 ^ m * Nat.descFactorial e m := Nat.mul_le_mul_left _ hdesc
          _ = 2 ^ m * (Nat.factorial m * Nat.choose e m) := by rw [hdesc_eq]
          _ = (2 ^ m * Nat.factorial m) * Nat.choose e m := by ring
          _ ≤ (2 ^ m * Nat.factorial m) * 2 ^ e := Nat.mul_le_mul_left _ hchoose_le
      have hmax : 4 ^ m * (2 ^ m * Nat.factorial m) ≤
          max (4 ^ m * (2 ^ m * Nat.factorial m)) (4 ^ m * (2 * m + 1) ^ m) := le_max_left _ _
      calc 4 ^ m * (e + 1) ^ m
          ≤ 4 ^ m * (2 ^ m * Nat.factorial m * 2 ^ e) := Nat.mul_le_mul_left _ hpow
        _ = (4 ^ m * (2 ^ m * Nat.factorial m)) * 2 ^ e := by ring
        _ ≤ max _ _ * 2 ^ e := Nat.mul_le_mul_right _ hmax

private lemma four_mul_succ_le_eight_pow {e : ℕ} (he : 1 ≤ e) : 4 * (e + 1) ≤ 8 ^ e := by
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases h0 : e = 0
    · subst h0; decide
    · have := ih (by omega)
      have h8 : 8 ^ (e + 1) = 8 * 8 ^ e := by rw [pow_succ']
      omega

private lemma card_R2_pow_bound (m : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (R2 n).card ^ m ≤ C * n := by
  obtain ⟨B, hB1, hB⟩ := exists_exp_bound m
  have hstrong : ∀ n : ℕ, 1 ≤ n →
      (R2 n).card ^ m ≤ 4 ^ m * B ^ ((n.primeFactors.filter (· < 8 ^ m)).card) * n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · subst hn1
        have hR1 : (R2 1).card ≤ 4 := by
          have hsub : R2 1 ⊆ {(1, 0), (-1, 0), (0, 1), (0, -1)} := by
            intro ⟨a, b⟩ h
            rw [mem_R2_iff] at h
            push_cast at h
            have ha := int_sq_le_one (by nlinarith [sq_nonneg b])
            have hb := int_sq_le_one (by nlinarith [sq_nonneg a])
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
            all_goals first | decide | norm_num at h
          exact le_trans (Finset.card_le_card hsub) (by decide)
        have hpow : (R2 1).card ^ m ≤ 4 ^ m := Nat.pow_le_pow_left hR1 m
        simpa using hpow
      · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
        obtain ⟨e, r, hnpr, hner⟩ := exists_prime_pow_split hp n (by omega)
        have he1 : 1 ≤ e := by
          by_contra he0
          have hez : e = 0 := by omega
          rw [hez, pow_zero, one_mul] at hner
          exact hnpr (hner ▸ hpn)
        have hr1 : 1 ≤ r := by
          by_contra hr0
          have hrz : r = 0 := by omega
          rw [hrz, mul_zero] at hner
          omega
        have hpe_ge2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
        have hr_lt : r < n := by rw [hner]; nlinarith only [hpe_ge2, hr1]
        have hcop : Nat.Coprime (p ^ e) r := (hp.coprime_iff_not_dvd.mpr hnpr).pow_left e
        have hmul_R2 : (R2 n).card ≤ 4 * (e + 1) * (R2 r).card := by
          rw [hner]
          exact le_trans (card_R2_mul_le (by omega) hr1 hcop)
            (Nat.mul_le_mul_right _ (card_R2_prime_pow_le hp e))
        have hih := ih r hr_lt hr1
        have hpf_eq : n.primeFactors = insert p r.primeFactors := by
          ext q
          simp only [Nat.mem_primeFactors, Finset.mem_insert]
          constructor
          · rintro ⟨hq, hqn, _⟩
            rw [hner] at hqn
            rcases hq.dvd_mul.mp hqn with hqp | hqr
            · left
              have hq1 := hq.dvd_of_dvd_pow hqp
              exact (hp.eq_one_or_self_of_dvd q hq1).resolve_left hq.ne_one
            · right; exact ⟨hq, hqr, by omega⟩
          · rintro (rfl | ⟨hq, hqr, _⟩)
            · exact ⟨hp, hpn, by omega⟩
            · exact ⟨hq, hner ▸ dvd_mul_of_dvd_right hqr _, by omega⟩
        have hp_not_mem : p ∉ r.primeFactors := by
          simp only [Nat.mem_primeFactors, not_and]
          intro _ hdiv _
          exact hnpr hdiv
        by_cases hpsmall : p < 8 ^ m
        · have hcard_filt :
              (n.primeFactors.filter (· < 8 ^ m)).card =
                (r.primeFactors.filter (· < 8 ^ m)).card + 1 := by
            rw [hpf_eq, Finset.filter_insert, if_pos hpsmall, Finset.card_insert_of_notMem]
            intro hmem
            exact hp_not_mem (Finset.mem_filter.mp hmem).1
          have hstep : (4 * (e + 1)) ^ m ≤ B * p ^ e :=
            le_trans (hB e) (Nat.mul_le_mul_left B (Nat.pow_le_pow_left hp.two_le e))
          calc (R2 n).card ^ m
              ≤ (4 * (e + 1) * (R2 r).card) ^ m := Nat.pow_le_pow_left hmul_R2 m
            _ = (4 * (e + 1)) ^ m * (R2 r).card ^ m := by rw [mul_pow]
            _ ≤ (B * p ^ e) * (4 ^ m * B ^ ((r.primeFactors.filter (· < 8 ^ m)).card) * r) :=
                Nat.mul_le_mul hstep hih
            _ = 4 ^ m * B ^ ((r.primeFactors.filter (· < 8 ^ m)).card + 1) * (p ^ e * r) := by
                rw [pow_succ']; ring
            _ = 4 ^ m * B ^ ((n.primeFactors.filter (· < 8 ^ m)).card) * n := by
                rw [hcard_filt, hner]
        · have hcard_filt :
              (n.primeFactors.filter (· < 8 ^ m)).card =
                (r.primeFactors.filter (· < 8 ^ m)).card := by
            rw [hpf_eq, Finset.filter_insert, if_neg hpsmall]
          have hstep : (4 * (e + 1)) ^ m ≤ p ^ e := by
            calc (4 * (e + 1)) ^ m
                ≤ (8 ^ e) ^ m := Nat.pow_le_pow_left (four_mul_succ_le_eight_pow he1) m
              _ = (8 ^ m) ^ e := by rw [← pow_mul, ← pow_mul, mul_comm]
              _ ≤ p ^ e := Nat.pow_le_pow_left (by omega) e
          calc (R2 n).card ^ m
              ≤ (4 * (e + 1) * (R2 r).card) ^ m := Nat.pow_le_pow_left hmul_R2 m
            _ = (4 * (e + 1)) ^ m * (R2 r).card ^ m := by rw [mul_pow]
            _ ≤ p ^ e * (4 ^ m * B ^ ((r.primeFactors.filter (· < 8 ^ m)).card) * r) :=
                Nat.mul_le_mul hstep hih
            _ = 4 ^ m * B ^ ((n.primeFactors.filter (· < 8 ^ m)).card) * n := by
                rw [hcard_filt, hner]; ring
  refine ⟨4 ^ m * B ^ (8 ^ m), Nat.succ_le_of_lt (by positivity), fun n hn => ?_⟩
  have hfilt_le : (n.primeFactors.filter (· < 8 ^ m)).card ≤ 8 ^ m := by
    have hsub : n.primeFactors.filter (· < 8 ^ m) ⊆ Finset.range (8 ^ m) := by
      intro p hp
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa [Finset.card_range] using Finset.card_le_card hsub
  have hBpow : B ^ ((n.primeFactors.filter (· < 8 ^ m)).card) ≤ B ^ (8 ^ m) :=
    Nat.pow_le_pow_right hB1 hfilt_le
  calc (R2 n).card ^ m
      ≤ 4 ^ m * B ^ ((n.primeFactors.filter (· < 8 ^ m)).card) * n := hstrong n hn
    _ ≤ 4 ^ m * B ^ (8 ^ m) * n :=
        Nat.mul_le_mul_right n (Nat.mul_le_mul_left (4 ^ m) hBpow)

private lemma card_sq_filter_le_R2 (n : ℕ) :
    ((Finset.range (n + 1)).filter fun x =>
      (∀ p : ℕ, p.Prime → p ∣ x → p ^ 2 ∣ x) ∧
      (∀ p : ℕ, p.Prime → p ∣ (n - x) → p ^ 2 ∣ (n - x)) ∧
      (∃ m : ℕ, x = m ^ 2) ∧ (∃ m : ℕ, n - x = m ^ 2)).card ≤ (R2 n).card := by
  refine Finset.card_le_card_of_injOn (fun x => ((Nat.sqrt x : ℤ), (Nat.sqrt (n - x) : ℤ))) ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx
    rcases hx with ⟨hxlt, _, _, ⟨a, ha⟩, ⟨b, hb⟩⟩
    have ha_sq : Nat.sqrt x = a := by rw [ha, Nat.sqrt_eq']
    have hb_sq : Nat.sqrt (n - x) = b := by rw [hb, Nat.sqrt_eq']
    rw [Finset.mem_coe, mem_R2_iff, ha_sq, hb_sq]
    have hsum : a ^ 2 + b ^ 2 = n := by omega
    exact_mod_cast hsum
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
    obtain ⟨a, ha⟩ := hx.2.2.2.1
    obtain ⟨c, hc⟩ := hy.2.2.2.1
    have h1 : (Nat.sqrt x : ℤ) = (Nat.sqrt y : ℤ) := congrArg Prod.fst hxy
    have h2 : Nat.sqrt x = Nat.sqrt y := by exact_mod_cast h1
    rw [ha, hc, Nat.sqrt_eq', Nat.sqrt_eq'] at h2
    rw [ha, hc, h2]

theorem main_proof : OMA.R_Erdos943_erdos_943_R1_H2_R2.H1 := by
  intro k hk
  obtain ⟨C, hC1, hC⟩ := card_R2_pow_bound (2 * k)
  refine ⟨max 1 (4 ^ k * C), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnC : 4 ^ k * C ≤ n := le_trans (le_max_right _ _) hn
  set S := ((Finset.range (n + 1)).filter fun x =>
      (∀ p : ℕ, p.Prime → p ∣ x → p ^ 2 ∣ x) ∧
      (∀ p : ℕ, p.Prime → p ∣ (n - x) → p ^ 2 ∣ (n - x)) ∧
      (∃ m : ℕ, x = m ^ 2) ∧ (∃ m : ℕ, n - x = m ^ 2)).card
  have hS : S ≤ (R2 n).card := card_sq_filter_le_R2 n
  have hsq : (S ^ k * 2 ^ k) ^ 2 ≤ n ^ 2 := by
    calc (S ^ k * 2 ^ k) ^ 2
        = S ^ (2 * k) * 4 ^ k := by
          rw [mul_pow, ← pow_mul, ← pow_mul, show k * 2 = 2 * k by ring,
            show 2 ^ (2 * k) = (2 ^ 2) ^ k by rw [← pow_mul]]
          norm_num
      _ ≤ (R2 n).card ^ (2 * k) * 4 ^ k :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hS (2 * k))
      _ ≤ (C * n) * 4 ^ k := Nat.mul_le_mul_right _ (hC n hn1)
      _ = (4 ^ k * C) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n hnC
      _ = n ^ 2 := by ring
  change S ^ k * 2 ^ k ≤ n
  nlinarith only [hsq]

end OMA.P_Erdos943_erdos_943_R1_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos943_erdos_943_R1_H2_R2.H1 :=
  OMA.P_Erdos943_erdos_943_R1_H2_R2_H1.main_proof
