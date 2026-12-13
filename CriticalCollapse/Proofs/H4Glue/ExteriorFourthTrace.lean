module

public import CriticalCollapse.Proofs.H4Glue.SqrtJetBounds
public import CriticalCollapse.Proofs.H4Glue.ExteriorJetWeights

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set

/-- Graph node H4-EXT (H4-CHECK L240–246): recover and bound the
fourth scalar jet from the differentiated transport integral and the
printed scalar/radius rows. Square-root weights and C4 scalar regularity
are both derived. The coefficient is independent of the evaluation V. -/
theorem h4Ext_fourth_trace_bound {a b U w C CY : ℝ} {r f H : ℝ → ℝ}
    (hab : a < b) (hU : 0 < U) (hC : 2 ≤ C) (hCY : 0 ≤ CY)
    (hr : ContDiffOn ℝ 3 r (Icc a b)) (hf : ContDiffOn ℝ 3 f (Icc a b))
    (hpos : ∀ v ∈ Icc a b, 0 < r v)
    (hrad : ∀ v ∈ Icc a b, U/4 ≤ r v)
    (hr1 : ∀ v ∈ Icc a b, |derivWithin r (Icc a b) v| ≤ C*U^(w+1))
    (hr2 : ∀ v ∈ Icc a b, |iteratedDerivWithin 2 r (Icc a b) v| ≤ C*U^(2*w+1))
    (hr3 : ∀ v ∈ Icc a b, |iteratedDerivWithin 3 r (Icc a b) v| ≤ C*U^(3*w+1))
    (hf1 : ∀ v ∈ Icc a b, |derivWithin f (Icc a b) v| ≤ C*U^w)
    (hf2 : ∀ v ∈ Icc a b, |iteratedDerivWithin 2 f (Icc a b) v| ≤ C*U^(2*w))
    (hf3 : ∀ v ∈ Icc a b, |iteratedDerivWithin 3 f (Icc a b) v| ≤ C*U^(3*w))
    (hH : ContinuousOn H (Icc a b))
    (hHbound : ∀ v ∈ Icc a b, |H v| ≤ CY*U^(4*w+1/2))
    (hd : ∀ v ∈ Icc a b, HasDerivWithinAt
      (iteratedDerivWithin 2
        (fun t => Real.sqrt (r t)*derivWithin f (Icc a b) t) (Icc a b))
      (H v) (Icc a b) v) :
    ContDiffOn ℝ 4 f (Icc a b) ∧
    ContinuousOn (iteratedDerivWithin 4 f (Icc a b)) (Icc a b) ∧
    (∀ v ∈ Icc a b, |iteratedDerivWithin 4 f (Icc a b) v| ≤
      8*(max (2*C^8) CY)^3*U^(4*w)) := by
  have hs : ContDiffOn ℝ 3 (fun v => Real.sqrt (r v)) (Icc a b) :=
    hr.sqrt (fun v hv => (hpos v hv).ne')
  have he := h4Ext_recover_fourth hab hs hf
    (fun v hv => Real.sqrt_pos.mpr (hpos v hv)) hH hd
  refine ⟨he.1,he.2.1,?_⟩
  intro v hv
  have hC1 : 1 ≤ C := le_trans (by norm_num) hC
  have hC0 : 0 ≤ C := le_trans zero_le_one hC1
  have hc8 : C ≤ C^8 := by
    simpa only [pow_one] using pow_le_pow_right₀ hC1 (by norm_num : (1:ℕ) ≤ 8)
  have hCH : C ≤ max (2*C^8) CY :=
    (hc8.trans (by nlinarith only [pow_nonneg hC0 8])).trans (le_max_left _ _)
  have hbig : 1 ≤ max (2*C^8) CY := hC1.trans hCH
  have hj := h4Ext_sqrt_jet_bounds hab hr hpos hv hU hC (hrad v hv)
    (hr1 v hv) (hr2 v hv) (hr3 v hv)
  have hz : |(Real.sqrt (r v))⁻¹| ≤ C*U^(-1/2:ℝ) := by
    simpa only [neg_div] using h4Rii_invSqrt_bound hU hC (hrad v hv)
  have hh := h4Ext_fourth_jet_weight hU hbig
    (hz.trans (mul_le_mul_of_nonneg_right hCH (by positivity)))
    ((hHbound v hv).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    (hj.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    (hj.2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    (hj.2.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    ((hf1 v hv).trans (mul_le_mul_of_nonneg_right hCH (by positivity)))
    ((hf2 v hv).trans (mul_le_mul_of_nonneg_right hCH (by positivity)))
    ((hf3 v hv).trans (mul_le_mul_of_nonneg_right hCH (by positivity)))
  rw [he.2.2 v hv]
  convert hh using 1
  congr 1
  simp only [iteratedDerivWithin_one]
  ring

end CriticalCollapse.H4Glue
