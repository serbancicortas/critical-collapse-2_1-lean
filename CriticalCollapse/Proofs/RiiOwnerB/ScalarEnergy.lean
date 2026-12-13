module

public import CriticalCollapse.Proofs.RiiOwnerB.WaveTransport
public import CriticalCollapse.Proofs.RiiOwnerB.LapseTransport
public import CriticalCollapse.Proofs.RiiOwnerB.ScalarPointwise

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set MeasureTheory DoubleNull

/-- Graph node RII-DUPHI (RII-MAIN-GAPS §5.3(c)): Cauchy–Schwarz on the
actual finite source interval, including zero energy and collapsed intervals. -/
theorem integral_abs_le_sqrt_energy {a b E : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hE : (∫ t in a..b, f t ^ 2) ≤ E) :
    (∫ t in a..b, |f t|) ≤ Real.sqrt (b - a) * Real.sqrt E := by
  rcases eq_or_lt_of_le hab with heq | hlt
  · subst b
    simp only [intervalIntegral.integral_same, sub_self, Real.sqrt_zero, zero_mul, le_refl]
  let L := b - a
  let K := ∫ t in a..b, |f t|
  have hL : 0 < L := by dsimp [L]; linarith
  have hK : 0 ≤ K := intervalIntegral.integral_nonneg hab (fun _ _ => abs_nonneg _)
  have hEi : 0 ≤ ∫ t in a..b, f t ^ 2 := intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
  have hE0 : 0 ≤ E := hEi.trans hE
  have hi : IntervalIntegrable (fun t => f t ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab
  have hiabs : IntervalIntegrable (fun t => |f t|) volume a b :=
    hf.abs.intervalIntegrable_of_Icc hab
  have hnonneg : 0 ≤ ∫ t in a..b, (L * |f t| - K) ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
  have he : (∫ t in a..b, (L * |f t| - K) ^ 2) =
      L ^ 2 * (∫ t in a..b, f t ^ 2) - L * K ^ 2 := by
    calc
      _ = ∫ t in a..b, (L ^ 2 * f t ^ 2 - (2 * L * K) * |f t| + K ^ 2) := by
        apply intervalIntegral.integral_congr
        intro t _
        change (L * |f t| - K) ^ 2 = L ^ 2 * f t ^ 2 - (2 * L * K) * |f t| + K ^ 2
        rw [sub_sq, mul_pow, sq_abs]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add ((hi.const_mul _).sub (hiabs.const_mul _))
          intervalIntegrable_const,
          intervalIntegral.integral_sub (hi.const_mul _) (hiabs.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const]
        change L ^ 2 * _ - (2 * L * K) * K + (b - a) • K ^ 2 = _
        rw [smul_eq_mul]
        dsimp only [L]
        ring
  rw [he] at hnonneg
  have hsq : K ^ 2 ≤ L * E := by
    have haux : 0 ≤ L * (L * (∫ t in a..b, f t ^ 2) - K ^ 2) := by nlinarith only [hnonneg]
    have haux' := nonneg_of_mul_nonneg_right haux hL
    nlinarith [mul_le_mul_of_nonneg_left hE hL.le]
  have hsqrt : (Real.sqrt L * Real.sqrt E) ^ 2 = L * E := by
    rw [mul_pow, Real.sq_sqrt hL.le, Real.sq_sqrt hE0]
  change K ≤ Real.sqrt L * Real.sqrt E
  nlinarith only [hsq, hsqrt, hK, mul_nonneg (Real.sqrt_nonneg L) (Real.sqrt_nonneg E)]

/-- Graph node RII-DUPHI (RII-MAIN-GAPS §5.3(c),(f)): the incoming
weighted scalar oscillation is controlled by the actual outgoing slice
energy and the interval length. This is the analytic Cauchy–Schwarz step,
with no pointwise outgoing scalar estimate assumed. -/
theorem incomingScalar_energy_oscillation {Λ u a b X E : ℝ} {D : Set (ℝ × ℝ)}
    {O R Φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ D O R Φ) (hab : a ≤ b) (hX : 0 < X)
    (hseg : ∀ V ∈ Icc a b, (u, V) ∈ D)
    (hpi : ∀ V ∈ Icc a b, (u, V) ∈ closure (interior D))
    (hrad : ∀ V ∈ Icc a b, X / 4 ≤ R (u, V))
    (hru : ∀ V ∈ Icc a b, |partialU D R (u, V)| ≤ 1)
    (hE : (∫ V in a..b, partialV D Φ (u, V) ^ 2) ≤ E) :
    |Real.sqrt (R (u, b)) * partialU D Φ (u, b) -
      Real.sqrt (R (u, a)) * partialU D Φ (u, a)| ≤
      X ^ (-(1 / 2) : ℝ) * Real.sqrt (b - a) * Real.sqrt E := by
  let F : ℝ × ℝ → ℝ := fun p => Real.sqrt (R p) * partialU D Φ p
  have hmap : MapsTo (fun V => (u, V)) (Icc a b) D := hseg
  have hline : ContinuousOn (fun V : ℝ => (u, V)) (Icc a b) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hRad : ∀ V ∈ Icc a b, 0 < R (u, V) := fun V hV =>
    (by positivity : 0 < X / 4).trans_le (hrad V hV)
  have hφv : ContinuousOn (fun V => partialV D Φ (u, V)) (Icc a b) :=
    (contDiffOn_partialV (n := 1) hsol.2.2.2.2.1 hsol.2.1).continuousOn.comp hline hmap
  have hg : ContinuousOn (fun V => partialV D F (u, V)) (Icc a b) := by
    have hc := (((hsol.2.2.2.1.continuousOn.comp hline hmap).sqrt.const_mul 2).inv₀
      (fun V hV => mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (hRad V hV)).ne')).mul
      ((contDiffOn_partialU (n := 1) (hsol.2.2.2.1.of_le (by norm_num)) hsol.2.1).continuousOn.comp hline hmap)
    apply (hc.mul hφv).neg.congr
    intro V hV
    dsimp only [Function.comp_def, Pi.neg_apply, Pi.mul_apply, Pi.inv_apply, F]
    rw [weightedWave_partialV hsol (hseg V hV) (hpi V hV) (hRad V hV)]
    ring
  have hFc : ContinuousOn (fun V => F (u, V)) (Icc a b) :=
    (hsol.2.2.2.1.continuousOn.comp hline hmap).sqrt.mul
      ((contDiffOn_partialU (n := 1) hsol.2.2.2.2.1 hsol.2.1).continuousOn.comp hline hmap)
  have hFd : ∀ V ∈ Ioo a b, HasDerivAt (fun W => F (u, W)) (partialV D F (u, V)) V := by
    intro V hV
    have hV' : V ∈ Icc a b := ⟨hV.1.le, hV.2.le⟩
    have hd : DifferentiableWithinAt ℝ F D (u, V) :=
      ((hsol.2.2.2.1.differentiableOn (by norm_num) _ (hseg V hV')).hasFDerivWithinAt.sqrt
      (hRad V hV').ne').differentiableWithinAt.mul
      (differentiableWithinAt_partialU hsol.2.2.2.2.1 hsol.2.1 (hseg V hV'))
    have H := hd.hasFDerivWithinAt.comp_hasDerivWithinAt V
      ((hasDerivAt_const V u).prodMk (hasDerivAt_id V)).hasDerivWithinAt hmap
    have H' : HasDerivWithinAt (fun W => F (u, W)) (partialV D F (u, V)) (Icc a b) V := by
      simpa only [Function.comp_def, partialV] using H
    exact H'.hasDerivAt (Icc_mem_nhds hV.1 hV.2)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hFc hFd
    (hg.intervalIntegrable_of_Icc hab)
  have hbound (V : ℝ) (hV : V ∈ Icc a b) :
      |partialV D F (u, V)| ≤ X ^ (-(1 / 2) : ℝ) * |partialV D Φ (u, V)| := by
    rw [weightedWave_partialV hsol (hseg V hV) (hpi V hV) (hRad V hV), abs_neg,
      abs_div, abs_mul, abs_of_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (hRad V hV)))]
    have H := mul_le_mul (hru V hV) (inverse_sqrt_radius_le hX (hrad V hV))
      (by positivity : 0 ≤ 1 / (2 * Real.sqrt (R (u, V)))) (by norm_num : (0 : ℝ) ≤ 1)
    have H' := mul_le_mul_of_nonneg_right H (abs_nonneg (partialV D Φ (u, V)))
    convert H' using 1 <;> ring
  have hi := intervalIntegral.norm_integral_le_of_norm_le (f := fun V => partialV D F (u, V)) hab
    (Filter.Eventually.of_forall (fun V hV => by
      simpa only [Real.norm_eq_abs] using hbound V ⟨hV.1.le, hV.2⟩))
    ((hφv.abs.intervalIntegrable_of_Icc (μ := volume) hab).const_mul (X ^ (-(1 / 2) : ℝ)))
  rw [intervalIntegral.integral_const_mul, hFTC, Real.norm_eq_abs] at hi
  exact hi.trans (by
    have H := mul_le_mul_of_nonneg_left (integral_abs_le_sqrt_energy hab hφv hE)
      (Real.rpow_nonneg hX.le (-(1 / 2) : ℝ))
    simpa only [mul_assoc] using H)

end CriticalCollapse.RiiOwnerB
