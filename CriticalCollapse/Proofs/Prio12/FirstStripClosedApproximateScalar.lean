module

public import CriticalCollapse.Proofs.Prio12.FirstStripClosedCurveTraces
public import CriticalCollapse.Proofs.Prio12.FirstStripTraceExtension

@[expose] public section

namespace CriticalCollapse.Prio12
open Set

/-- RR-64-A (B2), RR-64A-CLOSE §2.2. The real-parameter approximate scalar
has the source values on the whole truncated first strip and the exact
outgoing equation at the matching curve. The extension of the traces
past the future cone disappears from both statements. -/
theorem rr64A_approximateScalarOnClosedStrip {c Λ uIn t : ℝ}
    (hc : 0 < c) (hc1 : c^2 < 1) (hΛ : Λ < 0)
    (hut : uIn < t) (ht : t < 0) {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D) (hφ : ContDiffOn ℝ 2 φ D)
    (hcurve : ∀ u ∈ Icc uIn t, (u,vCurve c Λ u) ∈ D ∧
      0 < r (u,vCurve c Λ u) ∧ 0 < partialV D r (u,vCurve c Λ u)) :
    let θC := fun v => Real.sqrt (r (uCurve c Λ v,v)) *
      partialV D φ (uCurve c Λ v,v) / partialV D r (uCurve c Λ v,v)
    let φC := fun u => φ (u,vCurve c Λ u)
    let E := regionII c Λ uIn
    ∃ Φ : ℝ × ℝ → ℝ, ContDiffOn ℝ 1 Φ E ∧
      EqOn Φ (phiA c Λ θC φC) {p | p.1 ∈ Icc uIn t ∧ p.2 ∈
        Icc (vCurve c Λ p.1) (vCurve c Λ t)} ∧
      ∀ u ∈ Icc uIn t,
        let p := (u,vCurve c Λ u)
        p ∈ E ∧ Φ p = φ p ∧
        partialV E Φ p = Real.sqrt (r p)*partialV D φ p/partialV D r p*
          dvRA c Λ p / Real.sqrt (|u|/2) := by
  intro θC φC E
  have hc0 := sq_pos_of_pos hc
  have hK := Riid288.curveK_pos c hΛ
  have hvc (u : ℝ) (hu : u < 0) : vCurve c Λ u < 0 := by
    rw [Riid288.vCurve_eq hc0]
    exact neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _))
  have hmono : StrictMonoOn (vCurve c Λ) (Iio 0) := by
    intro x hx y hy hxy
    rw [Riid288.vCurve_eq hc0,Riid288.vCurve_eq hc0,abs_of_neg hx,abs_of_neg hy]
    exact neg_lt_neg (mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow (neg_nonneg.mpr hy.le) (neg_lt_neg hxy)
        (by positivity : 0 < c^2+2)) hK)
  have huIn := hut.trans ht
  obtain ⟨hθ,hφC⟩ := rr64A_closedCurveTraces hc.ne' hΛ hut.le ht hD hr hφ hcurve
  obtain ⟨θE,hθE,hθEq⟩ := rr64A_extendTraceC1 (hmono huIn ht hut) (hvc t ht) hθ
  obtain ⟨φE,hφE,hφEq⟩ := rr64A_extendTraceC1 hut ht hφC
  obtain ⟨hΦ,hDer⟩ := Rii295.phiA_contDiffOn_and_partialV_arbitraryC hc hc1 hΛ huIn
    θE φE hθE hφE
  let Φ := phiA c Λ θE φE
  have hAgree : EqOn Φ (phiA c Λ θC φC) {p | p.1 ∈ Icc uIn t ∧
      p.2 ∈ Icc (vCurve c Λ p.1) (vCurve c Λ t)} := by
    intro p hp
    obtain ⟨hpu,hpv⟩ := hp
    simp only [Φ,phiA,hφEq hpu]
    congr 1
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hpv.1] at hv
    have hv' : v ∈ Icc (vCurve c Λ uIn) (vCurve c Λ t) :=
      ⟨(hmono.monotoneOn huIn (hpu.2.trans_lt ht) hpu.1).trans hv.1,hv.2.trans hpv.2⟩
    simp only [thetaA,hθEq hv',θC]
  refine ⟨Φ,hΦ,hAgree,?_⟩
  intro u hu p
  have hu0 := hu.2.trans_lt ht
  have hp : p ∈ E := ⟨hu.1,hu0,le_rfl,hvc u hu0⟩
  have hv : vCurve c Λ u ∈ Icc (vCurve c Λ uIn) (vCurve c Λ t) :=
    ⟨hmono.monotoneOn huIn hu0 hu.1,hmono.monotoneOn hu0 ht hu.2⟩
  have hEq := hAgree (x := p) ⟨hu,le_rfl,hv.2⟩
  have hΦval : Φ p = φ p := by
    simpa only [p,phiA,intervalIntegral.integral_same,add_zero,φC] using hEq
  refine ⟨hp,hΦval,?_⟩
  have hθp : thetaA c Λ θE p =
      Real.sqrt (r p)*partialV D φ p/partialV D r p := by
    simp only [p,thetaA,Riid288.uCurve_vCurve hc0 hΛ hu0,
      intervalIntegral.integral_same,Real.exp_zero,mul_one,hθEq hv]
  have H := hDer p hp
  change partialV E Φ p = thetaA c Λ θE p * dvRA c Λ p / Real.sqrt (-u/2) at H
  simpa only [hθp,abs_of_neg hu0] using H

end CriticalCollapse.Prio12
