module

public import Mathlib
public import CriticalCollapse.Proofs.B0.Regions

@[expose] public section

namespace CriticalCollapse.B0x287

open Set B0 Elem

/-- Graph node B0-HYP51#h1-threshold (using A1 II):
a unit L2 derivative bound and a uniform interval length give a uniform trace
bound. The elementary inequality 2|x| <= x²+1 suffices for the O(1) conclusion. -/
theorem h1_energyTrace {a M : ℝ} {ψ ψV : ℝ → ℝ} (ha : a < 0) (hM : -a ≤ M)
    (hψ : ContinuousOn ψ (Icc a 0)) (hψV : ContinuousOn ψV (Icc a 0))
    (hder : ∀ V ∈ Ioo a 0, HasDerivAt ψ (ψV V) V)
    (hzero : ψ a = 0) (henergy : (∫ V in a..0, ψV V ^ 2) ≤ 1) :
    |ψ 0| ≤ (1 + M) / 2 := by
  have hi : IntervalIntegrable ψV MeasureTheory.volume a 0 := hψV.intervalIntegrable_of_Icc ha.le
  have hi2 : IntervalIntegrable (fun V => ψV V ^ 2) MeasureTheory.volume a 0 :=
    (hψV.pow 2).intervalIntegrable_of_Icc ha.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.le hψ hder hi
  rw [hzero, sub_zero] at hftc
  have hn := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume) (f := ψV) ha.le
  have hib : IntervalIntegrable (fun V => (ψV V ^ 2 + 1) / 2) MeasureTheory.volume a 0 :=
    (((hψV.pow 2).add continuousOn_const).div_const 2).intervalIntegrable_of_Icc ha.le
  have hle : (∫ V in a..0, |ψV V|) ≤ ∫ V in a..0, (ψV V ^ 2 + 1) / 2 := by
    apply intervalIntegral.integral_mono_on ha.le hi.abs hib
    intro V hV
    nlinarith [sq_nonneg (|ψV V| - 1), sq_abs (ψV V)]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add hi2 intervalIntegrable_const,
    intervalIntegral.integral_const] at hle
  simp only [smul_eq_mul, mul_one, zero_sub] at hle
  rw [Real.norm_eq_abs, hftc] at hn
  simp only [Real.norm_eq_abs] at hn
  linarith

/-- Graph node B0-HYP51#h1-threshold: the matching
V interval has a length bound depending only on n and |Lambda|, for |u_in|<=1. -/
theorem h1_matchingLength {n : ℕ} {Λ uIn : ℝ} (hΛ : Λ < 0) (huIn : |uIn| ≤ 1) :
    -b0VC n Λ uIn ≤ b0K n Λ ^ (1 / (2 * (n : ℝ))) := by
  have hK := b0K_pos n hΛ
  have hp : |uIn| ^ (b0c n ^ 2 + 2) ≤ 1 :=
    Real.rpow_le_one (abs_nonneg _) huIn (by positivity)
  have hinner : |-b0K n Λ * |uIn| ^ (b0c n ^ 2 + 2)| ≤ b0K n Λ := by
    rw [abs_mul, abs_neg, abs_of_pos hK,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp hK.le
  simp only [b0VC, b0Vchart, b0vC, neg_neg]
  exact Real.rpow_le_rpow (abs_nonneg _) hinner (by positivity)

/-- Graph node B0-HYP51#h1-threshold (source L.1448,
L.1432-1434 and A1 II L.1535): the source decomposition and energy bound give
a cone-independent initial logarithmic error. -/
theorem h1_initialError {n : ℕ} {Λ uIn A : ℝ} {φa : ℝ} {φ0 ψ ψV : ℝ → ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (huIn : uIn < 0) (hu1 : |uIn| ≤ 1) (hA : 0 ≤ A)
    (hdecomp : φ0 uIn = φa + ψ 0)
    (hφa : |φa - (-b0c n * Real.log |uIn| + 2 * b0c n * Real.log 2)| ≤
      A * |uIn| ^ (2 - b0alpha n))
    (hψ : ContinuousOn ψ (Icc (b0VC n Λ uIn) 0))
    (hψV : ContinuousOn ψV (Icc (b0VC n Λ uIn) 0))
    (hder : ∀ V ∈ Ioo (b0VC n Λ uIn) 0, HasDerivAt ψ (ψV V) V)
    (hzero : ψ (b0VC n Λ uIn) = 0)
    (henergy : (∫ V in b0VC n Λ uIn..0, ψV V ^ 2) ≤ 1) :
    |φ0 uIn + b0c n * Real.log (-uIn)| ≤
      2 * b0c n * |Real.log 2| + A + (1 + b0K n Λ ^ (1 / (2 * (n : ℝ)))) / 2 := by
  have hVC : b0VC n Λ uIn < 0 := b0Vchart_neg (b0vC_neg n hΛ huIn)
  have htrace := h1_energyTrace hVC (h1_matchingLength hΛ hu1) hψ hψV hder hzero henergy
  have hp : |uIn| ^ (2 - b0alpha n) ≤ 1 :=
    Real.rpow_le_one (abs_nonneg _) hu1 (b0Par_two_sub_alpha n hn).2.1.le
  have hφa' : |φa - (-b0c n * Real.log (-uIn) + 2 * b0c n * Real.log 2)| ≤ A := by
    rw [abs_of_neg huIn] at hφa hp
    exact hφa.trans (by nlinarith)
  have hsum := abs_add_le (φa - (-b0c n * Real.log (-uIn) + 2 * b0c n * Real.log 2))
    (2 * b0c n * Real.log 2)
  have hsum2 := abs_add_le (φa + b0c n * Real.log (-uIn)) (ψ 0)
  rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (b0Par_c_pos n hn).le : 0 ≤ 2 * b0c n)] at hsum
  rw [hdecomp]
  have he : φa - (-b0c n * Real.log (-uIn) + 2 * b0c n * Real.log 2) +
      2 * b0c n * Real.log 2 = φa + b0c n * Real.log (-uIn) := by ring
  rw [he] at hsum
  have he2 : φa + ψ 0 + b0c n * Real.log (-uIn) =
      φa + b0c n * Real.log (-uIn) + ψ 0 := by ring
  rw [he2]
  linarith

end CriticalCollapse.B0x287
