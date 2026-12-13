module

public import CriticalCollapse.Proofs.Prio12.FirstStripClosedCurveTraces
public import CriticalCollapse.Proofs.Prio12.FirstStripTraceExtension
public import CriticalCollapse.Proofs.Prio12.FirstStripTraceExtensionTwo
public import CriticalCollapse.Proofs.Duphia302.Regularity

@[expose] public section

namespace CriticalCollapse.Prio12
open Set

/-- RR64B-CLOSE §3.4. The actual closed matching curve supplies the
traces for the order-two approximate scalar. The approximation built
with the extended traces has the source values on the first strip. -/
theorem rr64A_closedWaveTraces {c Λ uIn t : ℝ}
    (hc : c ≠ 0) (hc1 : c^2 < 1) (hΛ : Λ < 0)
    (hut : uIn < t) (ht : t < 0) {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D) (hφ : ContDiffOn ℝ 2 φ D)
    (hcurve : ∀ u ∈ Icc uIn t, (u,vCurve c Λ u) ∈ D ∧
      0 < r (u,vCurve c Λ u) ∧ 0 < partialV D r (u,vCurve c Λ u)) :
    let θC := fun v => Real.sqrt (r (uCurve c Λ v,v)) *
      partialV D φ (uCurve c Λ v,v) / partialV D r (uCurve c Λ v,v)
    let φC := fun u => φ (u,vCurve c Λ u)
    ∃ θE φE : ℝ → ℝ,
      ContDiffOn ℝ 1 θE (Ico (vCurve c Λ uIn) 0) ∧
      ContDiffOn ℝ 2 φE (Ico uIn 0) ∧
      EqOn θE θC (Icc (vCurve c Λ uIn) (vCurve c Λ t)) ∧
      EqOn φE φC (Icc uIn t) ∧
      ContDiffOn ℝ 2 (phiA c Λ θE φE) (regionII c Λ uIn) ∧
      EqOn (phiA c Λ θE φE) (phiA c Λ θC φC) {p | p.1 ∈ Icc uIn t ∧
        p.2 ∈ Icc (vCurve c Λ p.1) (vCurve c Λ t)} := by
  intro θC φC
  have hc0 := sq_pos_of_ne_zero hc
  have hK := Riid288.curveK_pos c hΛ
  have huIn := hut.trans ht
  have hvt : vCurve c Λ t < 0 := by
    rw [Riid288.vCurve_eq hc0]
    exact neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) _))
  have hmono : StrictMonoOn (vCurve c Λ) (Iio 0) := by
    intro x hx y hy hxy
    rw [Riid288.vCurve_eq hc0,Riid288.vCurve_eq hc0,abs_of_neg hx,abs_of_neg hy]
    exact neg_lt_neg (mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow (neg_nonneg.mpr hy.le) (neg_lt_neg hxy)
        (by positivity : 0 < c^2+2)) hK)
  have hcurveC2 : ContDiffOn ℝ 2 (vCurve c Λ) (Icc uIn t) := by
    have hpow : ContDiffOn ℝ 2 (fun u : ℝ => (-u)^(c^2+2)) (Icc uIn t) :=
      contDiffOn_id.neg.rpow_const_of_ne (fun u hu => neg_ne_zero.mpr (hu.2.trans_lt ht).ne)
    apply ((contDiffOn_const.mul hpow).neg.congr)
    intro u hu
    rw [Riid288.vCurve_eq hc0,abs_of_neg (hu.2.trans_lt ht)]
  have hφC : ContDiffOn ℝ 2 φC (Icc uIn t) :=
    hφ.comp (contDiffOn_id.prodMk hcurveC2) (fun u hu => (hcurve u hu).1)
  obtain ⟨hθ,_⟩ := rr64A_closedCurveTraces hc hΛ hut.le ht hD hr hφ hcurve
  obtain ⟨θE,hθE,hθEq⟩ := rr64A_extendTraceC1 (hmono huIn ht hut) hvt hθ
  obtain ⟨φE,hφE,hφEq⟩ := rr64A_extendTraceC2 hut ht hφC
  refine ⟨θE,φE,hθE,hφE,hθEq,hφEq,
    Duphia302.phiA_contDiffOn_two hc hc1 hΛ huIn θE φE hθE hφE,?_⟩
  intro p hp
  obtain ⟨hpu,hpv⟩ := hp
  simp only [phiA,hφEq hpu]
  congr 1
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le hpv.1] at hv
  have hv' : v ∈ Icc (vCurve c Λ uIn) (vCurve c Λ t) :=
    ⟨(hmono.monotoneOn huIn (hpu.2.trans_lt ht) hpu.1).trans hv.1,hv.2.trans hpv.2⟩
  simp only [thetaA,hθEq hv',θC]

end CriticalCollapse.Prio12
