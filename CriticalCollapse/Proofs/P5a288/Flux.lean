module

public import CriticalCollapse.Proofs.Bt233.Edges
public import CriticalCollapse.Proofs.P52gData2.EdgeBounds

@[expose] public section
namespace CriticalCollapse.P5a288
open Set

/-- Graph node P:main-proposition-auxiliary-exterior-region#pointwise-dv-phi-low
(source L2131–2134): the one-dimensional Cauchy–Schwarz inequality in
squared form, proved on the closed interval used by the source flux. -/
theorem integral_sq_le_length_mul_integral_sq {g : ℝ → ℝ} {V : ℝ}
    (hV : 0 ≤ V) (hg : ContinuousOn g (Icc 0 V)) :
    (∫ t in 0..V, g t)^2 ≤ V * ∫ t in 0..V, (g t)^2 := by
  by_cases hzero : V = 0
  · subst V; simp
  have hpos : 0 < V := lt_of_le_of_ne hV (Ne.symm hzero)
  let A := ∫ t in 0..V, g t
  have hi : IntervalIntegrable g MeasureTheory.volume 0 V := hg.intervalIntegrable_of_Icc hV
  have hi2 : IntervalIntegrable (fun t => (g t)^2) MeasureTheory.volume 0 V :=
    (hg.pow 2).intervalIntegrable_of_Icc hV
  have hnon : 0 ≤ ∫ t in 0..V, (g t - A/V)^2 :=
    intervalIntegral.integral_nonneg_of_forall hV (fun t => sq_nonneg _)
  have he : (∫ t in 0..V, (g t - A/V)^2) =
      (∫ t in 0..V, (g t)^2) - 2*(A/V)*A + V*(A/V)^2 := by
    have hp : (fun t => (g t - A/V)^2) =
        fun t => (g t)^2 - (2*(A/V))*g t + (A/V)^2 := by funext t; ring
    rw [hp, intervalIntegral.integral_add (hi2.sub (hi.const_mul _))
      (intervalIntegrable_const), intervalIntegral.integral_sub hi2 (hi.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    rfl
  rw [he] at hnon
  have hm := mul_nonneg hV hnon
  have hcancel : V * ((∫ t in 0..V, (g t)^2) - 2*(A/V)*A + V*(A/V)^2) =
      V*(∫ t in 0..V, (g t)^2) - A^2 := by field_simp; ring
  rw [hcancel] at hm
  dsimp only [A] at hm
  linarith

/-- Graph node P:main-proposition-auxiliary-exterior-region#pointwise-dv-phi-low
(source L2131–2134; P51-P52-IMPROVE L78–80): FTC and the A4 flux
control a vanishing scalar jet. Only classical within-interval derivatives
are required; the bound includes V=0. -/
theorem vanishing_jet_bound_of_flux {f g : ℝ → ℝ} {V C W : ℝ}
    (hV : V ∈ Icc 0 1) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hf : ContinuousOn f (Icc 0 V)) (hg : ContinuousOn g (Icc 0 V))
    (hd : ∀ t ∈ Icc 0 V, HasDerivWithinAt f (g t) (Icc 0 V) t)
    (hz : f 0 = 0) (hflux : (∫ t in 0..V, (g t)^2) ≤ C^2*V^2*W^2) :
    |f V| ≤ C*V*W := by
  have hftc : (∫ t in 0..V, g t) = f V - f 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hV.1 hf
    · intro t ht
      exact (hd t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    · exact hg.intervalIntegrable_of_Icc hV.1
  rw [hz, sub_zero] at hftc
  have hcs := integral_sq_le_length_mul_integral_sq hV.1 hg
  rw [hftc] at hcs
  have he := mul_le_mul_of_nonneg_left hflux hV.1
  have hV3 : V^3 ≤ V^2 := by nlinarith [mul_le_mul_of_nonneg_right hV.2 (sq_nonneg V)]
  have hbound : (f V)^2 ≤ (C*V*W)^2 := by
    have hh := mul_le_mul_of_nonneg_left hV3 (by positivity : 0 ≤ C^2*W^2)
    nlinarith
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (mul_nonneg hC hV.1) hW)).mp (by simpa only [sq_abs] using hbound)

end CriticalCollapse.P5a288
