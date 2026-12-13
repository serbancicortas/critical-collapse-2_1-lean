module

public import CriticalCollapse.Proofs.RrChainC.SupplierDomainGeneral
public import CriticalCollapse.Proofs.RrChainA.SourceOutgoingWeights

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Elem GammaCe NCData RrChainC Rrx294

/-- STRIP2-CLOSE §3.1. The negative outgoing cone is split at the
actual background matching curve. The first interval is closed and
lies in Region I, and the second interval lies in Region II through
the matching endpoint. The epsilon seam is strictly before the split. -/
theorem strip2G_actualConeSplit {n : ℕ} (hn : 4 ≤ n)
    {c Λ eps uIn V0 : ℝ} (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)))
    (hΛ : Λ < 0) (he : 0 < eps) (he1 : eps ≤ 1/16)
    (hecut : eps ≤ 1/(16*(1+|Real.log (|Λ|)/Real.log 4|)))
    (huIn : uIn ≤ uEps eps)
    {D : NonCollapsingInteriorData (uEps eps) eps Λ}
    (E : NonCollapsingExteriorData D (epsilonSeam c Λ eps)
      (epsilonVSeam n c Λ eps) V0) :
    let vE := epsilonVSeam n c Λ eps
    let mid := coordV n (vCurve c Λ (uEps eps))
    vE < mid ∧ mid < 0 ∧
    (∀ V ∈ Icc vE mid, (uEps eps,inverseOutgoingChart n V) ∈ regionI c Λ uIn) ∧
    (∀ V ∈ Ico mid 0, (uEps eps,V) ∈ regionIIV n c Λ uIn) := by
  intro vE mid
  have hn1 : 1 ≤ n := by omega
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hcan : (7/8 : ℝ) ≤ c^2 := by
    rw [hc,le_div_iff₀ (by positivity)]
    linarith only [hnR]
  have hcan1 := (Phia285.canonicalParameter_bounds hn hc).2.1
  have hbg : vCurve c Λ (uEps eps) = vCurveEps c Λ 0 (uEps eps) :=
    (strip2Dt_backgroundCurve c Λ (uEps eps)).symm
  have hord := strip2Dt_supplierCurveOrder_general hΛ hcan hcan1 he he1 hecut
  rw [← hbg] at hord
  have hneg : vCurve c Λ (uEps eps) < 0 :=
    Riixi300.xi_vCurve_neg_of_neg (Phia285.canonicalParameter_bounds hn hc).2.2 hΛ D.ha
  have hvE : vE < 0 := (RrChainA.rrP_actualVSeamUnit D E he).1
  have hinv := RrChainA.rr651_inverseSeam (n := n) hn1 E.hvC.2
  have hVeq (V : ℝ) (hV : V < 0) :
      coordV n (inverseOutgoingChart n V) = V := by
    rw [inverseOutgoingChart_eq_b0vOfV]
    exact B0.b0Vchart_b0vOfV hn1 hV
  have hinvNeg (V : ℝ) (hV : V < 0) : inverseOutgoingChart n V < 0 := by
    rw [inverseOutgoingChart_eq_b0vOfV]
    exact B0.b0vOfV_neg hV
  have hmid : mid < 0 := B0.b0Vchart_neg hneg
  have hleft : vE < mid := by
    by_contra! h
    have H := (B0.b0Vchart_le_iff hn1 hneg E.hvC.2).1 (show mid ≤ coordV n (epsilonSeam c Λ eps) by
      rw [hinv,hVeq vE hvE]
      exact h)
    exact hord.not_ge H
  refine ⟨hleft,hmid,?_,?_⟩
  · intro V hV
    have hV0' := hV.2.trans_lt hmid
    have hlo := (B0.b0Vchart_le_iff hn1 E.hvC.2 (hinvNeg V hV0')).1 (by
      change coordV n (epsilonSeam c Λ eps) ≤ coordV n (inverseOutgoingChart n V)
      rw [hinv,hVeq vE hvE,hVeq V hV0']
      exact hV.1)
    have hup := (B0.b0Vchart_le_iff hn1 (hinvNeg V hV0') hneg).1 (by
      change coordV n (inverseOutgoingChart n V) ≤ mid
      rw [hVeq V hV0']
      exact hV.2)
    exact ⟨huIn,D.ha,E.hvC.1.trans hlo,hup⟩
  · intro V hV
    have hup := (B0.b0Vchart_le_iff hn1 hneg (hinvNeg V hV.2)).1 (by
      change mid ≤ coordV n (inverseOutgoingChart n V)
      rw [hVeq V hV.2]
      exact hV.1)
    exact ⟨(uEps eps,inverseOutgoingChart n V),⟨huIn,D.ha,hup,hinvNeg V hV.2⟩,
      Prod.ext rfl (hVeq V hV.2)⟩

end CriticalCollapse.RrChainD
