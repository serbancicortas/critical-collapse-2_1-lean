module

public import CriticalCollapse.Proofs.Prio12.FirstStripClosedApproximateScalar
public import CriticalCollapse.Proofs.Prio12.FirstStripCurveResidual

@[expose] public section

namespace CriticalCollapse.Prio12
open Set

/-- RR-64-A (B1)–(B2), RR-64A-CLOSE §2.2. The approximate scalar
constructed from a closed physical Region I solution has zero curve
error and the precise absolute first-derivative errors. The boundary
coefficient uses only the fixed radius, scalar, and curve bounds. -/
theorem rr64A_closedScalarBoundary {c Λ uIn t C Kmax : ℝ}
    (hc : 0 < c) (hc0 : (3/4 : ℝ) ≤ c^2) (hc1 : c^2 < 1) (hΛ : Λ < 0)
    (hut : uIn < t) (ht : t < 0) (hC : 0 ≤ C) (hKmax : Riid288.curveK c Λ ≤ Kmax)
    {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D) (hφ : ContDiffOn ℝ 2 φ D)
    (hcurve : ∀ u ∈ Icc uIn t,
      let p := (u,vCurve c Λ u)
      let U := |u|
      let Y := |p.2|
      p ∈ D ∧ 0 < r p ∧ 1/4 ≤ partialV D r p ∧ Y ≤ U ∧ U ≤ 1 ∧
      |r p-(p.2+U)/2| ≤ C*U^3 ∧
      |partialV D r p-1/2| ≤ C*U^(2-alphaC c) ∧
      |partialV D φ p-c/(Y+Real.sqrt (U*Y))| ≤ C*U^(1-alphaC c)) :
    let θC := fun v => Real.sqrt (r (uCurve c Λ v,v)) *
      partialV D φ (uCurve c Λ v,v) / partialV D r (uCurve c Λ v,v)
    let φC := fun u => φ (u,vCurve c Λ u)
    let E := regionII c Λ uIn
    let A := 2*C+Kmax
    let B := 4*(C+1/4)
    let M := (A+B+A*B)*(1+C)
    ∃ Φ : ℝ × ℝ → ℝ, ContDiffOn ℝ 1 Φ E ∧
      EqOn Φ (phiA c Λ θC φC) {p | p.1 ∈ Icc uIn t ∧ p.2 ∈
        Icc (vCurve c Λ p.1) (vCurve c Λ t)} ∧
      ∀ u ∈ Icc uIn t,
        let p := (u,vCurve c Λ u)
        Φ p = φ p ∧
        |partialV D r p-dvRA c Λ p| ≤ (C+1/4)*|u|^(2-alphaC c) ∧
        |partialV D φ p-partialV E Φ p| ≤ M*|u|^(3/2-alphaC c)*|p.2|^(-1/2 : ℝ) ∧
        |partialU D φ p-partialU E Φ p| ≤
          ((c^2+2)*M)*|u|^(1-alphaC c)*Real.sqrt (|p.2|/|u|) := by
  intro θC φC E A B M
  have hK := Riid288.curveK_pos c hΛ
  have hKm : 0 ≤ Kmax := hK.le.trans hKmax
  have hα : alphaC c ≤ 2 := by
    unfold alphaC
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc1.le) (show 0 ≤ c^2+2 by positivity)]
  have hcAbs : |c| ≤ 1 := by nlinarith only [sq_abs c,abs_nonneg c,hc1]
  obtain ⟨Φ,hΦ,hEq,hTrace⟩ := rr64A_approximateScalarOnClosedStrip hc hc1 hΛ hut ht hD hr hφ
    (fun u hu => by
      obtain ⟨hp,hr,hν,_⟩ := hcurve u hu
      exact ⟨hp,hr,by linarith⟩)
  refine ⟨Φ,hΦ,hEq,?_⟩
  intro u hu p
  obtain ⟨hp,hr',hν,hYU,hU1,hR,hRν,hS⟩ := hcurve u hu
  obtain ⟨_,hValue,hPhiV⟩ := hTrace u hu
  have hu0 := hu.2.trans_lt ht
  have hv : p.2 < 0 := by
    change vCurve c Λ u < 0
    rw [Riid288.vCurve_eq (sq_pos_of_pos hc)]
    exact neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hu0.ne) _))
  obtain ⟨hSlope,hRel⟩ :=
    rr64A_curveOutgoingResidual hΛ hu0 hU1 hc0 hc1 hr'.le hν hC hKmax hR hRν hPhiV
  have hOut : |partialV D φ p-partialV E Φ p| ≤ M*|u|^(3/2-alphaC c)*|p.2|^(-1/2 : ℝ) :=
    rr64A_curvePhysicalResidual (abs_pos.mpr hu0.ne) hU1 (abs_pos.mpr hv.ne)
      hYU hcAbs hα hC (by dsimp [A,B]; positivity) hS hRel
  refine ⟨hValue,hSlope,hOut,?_⟩
  exact rr64A_curveIncomingResidual hΛ hc.ne' hu0 (hφ.differentiableOn (by norm_num))
    (hΦ.differentiableOn (by norm_num)) (fun w hw => (hcurve w hw).1)
    (fun w hw => (hTrace w hw).1) hu (uniqueDiffOn_Icc hut u hu)
    (fun w hw => (hTrace w hw).2.1.symm) hOut

end CriticalCollapse.Prio12
