module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripSourceSlice
public import CriticalCollapse.Proofs.MiscBGB.FirstStripDomain
public import CriticalCollapse.Proofs.Riixi300.BulkGammaDvr

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set B0 Elem NCData Riixi300

/-- IIF-PHI matching curve (II-F-CLOSE section 4.5): the perturbed
curve is the standard source curve at the perturbed parameter. -/
theorem firstStrip_epsilon_curve_eq {c Lambda eps : ℝ}
    (hc : cEps c eps ≠ 0) (u : ℝ) :
    vCurveEps c Lambda eps u = vCurve (cEps c eps) Lambda u := by
  rw [epsilon_curve_monomial hc, background_curve_monomial hc]
  simp only [curveCoeffEps, zEps, zC]
  rfl

/-- IIF-PHI vertical characteristic (II-F-CLOSE section 4.5).
The literal inverse matching point lies between the observation and
terminal incoming ray. Every intervening point remains on the actual
closed first strip, including the matching endpoint. -/
theorem firstStrip_vertical_segment {n : ℕ}
    {c Lambda eps uIn u v : ℝ} (hLambda : Lambda < 0)
    (he : 0 < eps) (hc : cEps c eps ≠ 0)
    (hu : u ∈ Icc uIn (Elem.uEps eps))
    (hvlo : vCurveEps c Lambda eps u ≤ v)
    (hvhi : v ≤ vCurveEps c Lambda eps (Elem.uEps eps)) :
    let uC := uCurve (cEps c eps) Lambda v
    let V := B0.b0Vchart n v
    uC ∈ Icc u (Elem.uEps eps) ∧ uC < 0 ∧
    vCurveEps c Lambda eps uC = v ∧
    (uC,V) ∈ firstStripCommonDomain n c Lambda eps uIn ∧
    ∀ t ∈ Icc |uC| |u|,
      (-t,V) ∈ firstStripCommonDomain n c Lambda eps uIn ∧
      -t ∈ Icc uIn (Elem.uEps eps) := by
  intro uC V
  have hE := Elem.uEps_neg he
  have hu0 := hu.2.trans_lt hE
  have hv0 := hvhi.trans_lt (vCurveEps_neg c Lambda eps _ hLambda hc hE)
  have hCurve := firstStrip_epsilon_curve_eq (Lambda := Lambda) hc
  have hUC : uC < 0 := uCurve_neg_of_neg hc hLambda hv0
  have hInv : vCurveEps c Lambda eps uC = v := by
    rw [hCurve]
    exact Riid288.vCurve_uCurve (sq_pos_of_ne_zero hc) hLambda hv0
  have hLower : u ≤ uC := by
    apply (vCurve_le_iff_le_uCurve hc hLambda hu0 hv0).1
    rwa [← hCurve]
  have hUpper : uC ≤ Elem.uEps eps := by
    by_contra! h
    have H := (vCurve_le_iff_le_uCurve hc hLambda hE hv0).2 h.le
    have hEq : vCurve (cEps c eps) Lambda (Elem.uEps eps) = v :=
      le_antisymm H (by rwa [← hCurve])
    have hRec := congrArg (uCurve (cEps c eps) Lambda) hEq
    rw [Riid288.uCurve_vCurve (sq_pos_of_ne_zero hc) hLambda hE] at hRec
    exact (ne_of_lt h) hRec
  have hC : uC ∈ Icc uIn (Elem.uEps eps) := ⟨hu.1.trans hLower,hUpper⟩
  have hChart (s : ℝ) (hs : s ∈ Icc uIn (Elem.uEps eps))
      (hsv : vCurveEps c Lambda eps s ≤ v) :
      (s,V) ∈ firstStripCommonDomain n c Lambda eps uIn :=
    ⟨(s,v),⟨hs,hsv,hvhi⟩,rfl⟩
  refine ⟨⟨hLower,hUpper⟩,hUC,hInv,hChart uC hC hInv.le,?_⟩
  intro t ht
  have htu : u ≤ -t := by rw [abs_of_neg hu0] at ht; linarith only [ht.2]
  have htC : -t ≤ uC := by rw [abs_of_neg hUC] at ht; linarith only [ht.1]
  have htI : -t ∈ Icc uIn (Elem.uEps eps) :=
    ⟨hu.1.trans htu,htC.trans hUpper⟩
  refine ⟨hChart (-t) htI ?_,htI⟩
  rw [hCurve]
  exact (vCurve_le_iff_le_uCurve hc hLambda (htC.trans_lt hUC) hv0).2 htC

end CriticalCollapse.MiscBGB
