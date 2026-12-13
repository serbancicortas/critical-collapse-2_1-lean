module

public import CriticalCollapse.Proofs.Upg277.TraceNormBound
public import CriticalCollapse.Proofs.MiscSmall.WeightedGlue

@[expose] public section
namespace CriticalCollapse.Upg277
open Set YClass ZClass
open scoped ENNReal

/-- Graph node C3-UPG(iv), far trace jet bound (619–622): the full physical low C2 norm and the far third
Holder seminorm give an explicit bound for every far trace jet up to
order three. The interval restriction uses within-domain derivatives. -/
theorem c3Upg_farTrace_jets_le {α l c B H : ℝ} {f : ℝ → ℝ}
    (hc : 0 < c) (hcl : c < l) (hα : 0 ≤ α) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hLow : ContDiffOn ℝ 2 f (Icc 0 l)) (hN : ckNorm 2 l f ≤ B)
    (hf : ContDiffOn ℝ 3 f (Icc c l))
    (hHolder : holderSemi1 α (Icc c l) (iteratedDerivWithin 3 f (Icc c l)) ≤ ENNReal.ofReal H) :
    ∀ j ≤ 3, ∀ x ∈ Icc c l,
      |iteratedDerivWithin j f (Icc c l) x| ≤ B+2*B/(l-c)+H*(l-c)^α := by
  have hu := uniqueDiffOn_Icc hcl
  have hlow (j : ℕ) (hj : j ≤ 2) (x : ℝ) (hx : x ∈ Icc c l) :
      |iteratedDerivWithin j f (Icc c l) x| ≤ B := by
    have he := MiscSmall.sw2Yglue_derivative_restrict hcl hc.le le_rfl hLow hj
    rw [he hx]
    exact (abs_le_ckNorm hLow hj ⟨hc.le.trans hx.1,hx.2⟩).trans hN
  have hd : ∀ x ∈ Icc c l, HasDerivWithinAt (iteratedDerivWithin 2 f (Icc c l))
      (iteratedDerivWithin 3 f (Icc c l) x) (Icc c l) x := by
    intro x hx
    simpa only [← iteratedDerivWithin_succ] using
      ((hf.differentiableOn_iteratedDerivWithin (m := 2) (by norm_num) hu) x hx).hasDerivWithinAt
  have h3 := c3Upg_top_sup_of_lower_and_holder hcl hα hH
    (hf.continuousOn_iteratedDerivWithin (by norm_num) hu) hd
    (hlow 2 le_rfl) (holder1_pairs_of_le hH hHolder)
  intro j hj x hx
  by_cases hj2 : j ≤ 2
  · exact (hlow j hj2 x hx).trans (by linarith [show 0 ≤ 2*B/(l-c)+H*(l-c)^α by positivity])
  · have hj3 : j=3 := by omega
    subst j
    have hh := h3 x hx
    linarith

end CriticalCollapse.Upg277
