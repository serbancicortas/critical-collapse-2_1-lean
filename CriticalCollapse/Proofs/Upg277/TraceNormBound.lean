module

public import CriticalCollapse.Proofs.Upg277.JetInterpolation
public import CriticalCollapse.Proofs.Upg277.BottomSupBound

@[expose] public section
namespace CriticalCollapse.Upg277
open Set YClass ZClass
open scoped ENNReal

/-- Graph node C3-UPG(iv), old outgoing norm interpolation
(619–622): a numerical C2 cap and a beta Holder
third-jet cap bound the C3 norm, while the weighted seminorm enters
linearly. All derivatives are taken within the closed interval. -/
theorem c3Upg_y3Norm_of_low_and_top {α l B H W : ℝ} {f : ℝ → ℝ}
    (hl : 0 < l) (hα : 1/2 ≤ α) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hf : MemY3 α l f) (hLow : ckNorm 2 l f ≤ B)
    (hHolder : holderSemi1 (α-1/2) (Icc 0 l) (iteratedDerivWithin 3 f (Icc 0 l)) ≤ ENNReal.ofReal H)
    (hWeighted : y3Semi α l f ≤ W) :
    y3Norm α l f ≤ B+2*B/l+H*l^(α-1/2)+W := by
  have hu := uniqueDiffOn_Icc hl
  have hd : ∀ x ∈ Icc 0 l, HasDerivWithinAt (iteratedDerivWithin 2 f (Icc 0 l))
      (iteratedDerivWithin 3 f (Icc 0 l) x) (Icc 0 l) x := by
    intro x hx
    exact YClass.hasDerivWithinAt_iter hf.1 hl (by norm_num : 2 < 3) hx
  have hc : ContinuousOn (iteratedDerivWithin 2 f (Icc 0 l)) (Icc 0 l) :=
    (hf.1.continuousOn_iteratedDerivWithin (by norm_num) hu)
  have h2 : ∀ x ∈ Icc 0 l, |iteratedDerivWithin 2 f (Icc 0 l) x| ≤ B :=
    fun x hx => (abs_le_ckNorm (hf.1.of_le (by norm_num) : ContDiffOn ℝ 2 f (Icc 0 l)) le_rfl hx).trans hLow
  have h3 := c3Upg_top_sup_of_lower_and_holder hl (by linarith : 0 ≤ α-1/2) hH hc hd h2
    (holder1_pairs_of_le hH hHolder)
  have hN : ckNorm 3 l f ≤ B+2*B/l+H*l^(α-1/2) := by
    apply ckNorm_le (by positivity)
    intro j hj x hx
    by_cases hj2 : j ≤ 2
    · exact ((abs_le_ckNorm (hf.1.of_le (by norm_num) : ContDiffOn ℝ 2 f (Icc 0 l)) hj2 hx).trans hLow).trans
        (by linarith [show 0 ≤ 2*B/l+H*l^(α-1/2) by positivity])
    · have hj3 : j=3 := by omega
      subst j
      have hh := h3 x hx
      simp only [sub_zero] at hh
      linarith
  change ckNorm 3 l f+y3Semi α l f ≤ _
  linarith

end CriticalCollapse.Upg277
