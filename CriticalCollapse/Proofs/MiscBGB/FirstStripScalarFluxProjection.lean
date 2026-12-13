module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripVerticalGeometry

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set B0 Elem NCData MeasureTheory intervalIntegral

/-- IIF-PHI energy projection (II-F-CLOSE section 4.4, H1).
The full triangular B1 energy expression controls its reflected
outgoing flux. Both integral orientations and nonnegativity of the
nested bulk integral follow from the actual inverse matching curve.
The displayed energy row is an analytic input, not a named complete
RR-64-C1 predecessor. No integrability premise is required for this
nonnegative projection. -/
theorem iifPhi_actual_reflected_flux {n : ℕ} (hn : 1 ≤ n)
    {c Lambda eps uIn u v B d : ℝ} {P : ℝ × ℝ → ℝ}
    (hLambda : Lambda < 0) (he : 0 < eps) (hc : cEps c eps ≠ 0)
    (hu : u ∈ Icc uIn (Elem.uEps eps))
    (hvlo : vCurveEps c Lambda eps u ≤ v)
    (hvhi : v ≤ vCurveEps c Lambda eps (Elem.uEps eps)) :
    let V := B0.b0Vchart n v
    let VC := fun x => B0.b0Vchart n (vCurveEps c Lambda eps x)
    let uC := uCurve (cEps c eps) Lambda v
    (hB1 : (∫ y in VC u..V, (P (u,y))^2)+
      (∫ x in u..uC, ∫ y in VC x..V, |x|⁻¹*(P (x,y))^2) ≤ B*eps^2*|u|^d) →
    (∫ t in |V|..|VC u|, (P (u,-t))^2) ≤ B*eps^2*|u|^d := by
  intro V VC uC hB1
  obtain ⟨hUC,hUC0,hInv,_,hSeg⟩ := firstStrip_vertical_segment (n := n) hLambda he hc hu hvlo hvhi
  have hu0 := hu.2.trans_lt (Elem.uEps_neg he)
  have hv0 := hvhi.trans_lt (vCurveEps_neg c Lambda eps _ hLambda hc (Elem.uEps_neg he))
  have hV : V < 0 := B0.b0Vchart_neg hv0
  have hVC : VC u < 0 := B0.b0Vchart_neg (hvlo.trans_lt hv0)
  have hBulk : 0 ≤ ∫ x in u..uC, ∫ y in VC x..V, |x|⁻¹*(P (x,y))^2 := by
    apply intervalIntegral.integral_nonneg hUC.1
    intro x hx
    have hx0 : x < 0 := hx.2.trans_lt hUC0
    have hxI : |x| ∈ Icc |uC| |u| := by
      rw [abs_of_neg hx0,abs_of_neg hUC0,abs_of_neg hu0]
      exact ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩
    have hp := (hSeg |x| hxI).1
    rw [abs_of_neg hx0,neg_neg] at hp
    have hVCle : VC x ≤ V :=
      ((firstStripCommonDomain_iff hn hLambda he hc (x,V)).1 hp).2.1
    exact intervalIntegral.integral_nonneg_of_forall hVCle (fun y => by positivity)
  have hFlux : (∫ t in |V|..|VC u|, (P (u,-t))^2) = ∫ y in VC u..V, (P (u,y))^2 := by
    have hh := intervalIntegral.integral_comp_neg (f := fun y => (P (u,y))^2)
      (a := |V|) (b := |VC u|)
    simpa only [abs_of_neg hV,abs_of_neg hVC,neg_neg] using hh
  rw [hFlux]
  linarith only [hB1,hBulk]

end CriticalCollapse.MiscBGB
