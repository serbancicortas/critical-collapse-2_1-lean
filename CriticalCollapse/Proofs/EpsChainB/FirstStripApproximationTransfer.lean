module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripPowerTransfer
public import CriticalCollapse.Proofs.Eps290.Approximate
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.Riid288.Main
public import CriticalCollapse.Proofs.Riixi300.RiiXi

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set NCData Elem

/-- RR-64-B1, RR64B-CLOSE §3.4. The matching traces on the closed
segment determine the first derivatives and mixed derivative of the approximate
scalar at all covered points. Agreement of the traces is only needed
up to the finite matching endpoint. The derivative domains may differ. -/
theorem firstStrip_approximationTransfer {c Λ eps uIn : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hd : cEps c eps ≠ 0)
    (ha : (cEps c eps)^2 < 1)
    {θ₁ θ₂ φ₁ φ₂ : ℝ → ℝ} {T : Set (ℝ × ℝ)} :
    let t := uEps eps
    let d := cEps c eps
    let b := 1-d^2
    let S := {q : ℝ × ℝ | q ∈ regionIIEps uIn t c Λ eps ∧ q.2 ≤ vCurveEps c Λ eps t}
    let E := (fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)) '' S
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
    let Φ₁ := phiA d Λ θ₁ φ₁ ∘ w
    let Φ₂ := phiA d Λ θ₂ φ₂ ∘ w
    EqOn θ₁ θ₂ (Icc (vCurve d Λ uIn) (vCurve d Λ t)) →
    EqOn φ₁ φ₂ (Icc uIn t) →
    ContDiffOn ℝ 2 Φ₂ E → UniqueDiffOn ℝ E → T ⊆ E → UniqueDiffOn ℝ T →
    EqOn Φ₁ Φ₂ E ∧ EqOn (partialU T Φ₁) (partialU E Φ₂) T ∧
      EqOn (partialV T Φ₁) (partialV E Φ₂) T ∧
      EqOn (partialU T (partialV T Φ₁)) (partialU E (partialV E Φ₂)) T := by
  intro t d b S E w Φ₁ Φ₂ hθ hφ hΦ₂ hE hTE hT
  have ht := uEps_neg he
  have hb : 0 < b := sub_pos.mpr ha
  have hCurve := congrFun (Eps290.vCurveEps_eq_vCurve c Λ eps)
  have hMono : MonotoneOn (vCurve d Λ) (Iio (0:ℝ)) := by
    intro x hx y hy hxy
    rw [Riid288.vCurve_eq (sq_pos_of_ne_zero hd),
      Riid288.vCurve_eq (sq_pos_of_ne_zero hd)]
    apply neg_le_neg
    apply mul_le_mul_of_nonneg_left _ (Riid288.curveK_pos d hΛ).le
    apply Real.rpow_le_rpow (abs_nonneg _) _ (by positivity)
    rw [abs_of_neg (show x < 0 from hx),abs_of_neg (show y < 0 from hy)]
    exact neg_le_neg hxy
  have hEq : EqOn Φ₁ Φ₂ E := by
    rintro _ ⟨p,hp,rfl⟩
    have hpv := hp.2.trans_lt (vCurveEps_neg c Λ eps t hΛ hd ht)
    have hw : w (p.1,negativePowerChart b p.2) = p := by
      simp only [w,negativePowerChart_inverse hb.ne' hpv,Prod.eta]
    change phiA d Λ θ₁ φ₁ (w _) = phiA d Λ θ₂ φ₂ (w _)
    rw [hw]
    have hu : p.1 ∈ Icc uIn t := ⟨hp.1.1,hp.1.2.1⟩
    simp only [phiA,hφ hu]
    congr 1
    apply intervalIntegral.integral_congr
    have hLow : vCurve d Λ p.1 ≤ p.2 := (hCurve p.1) ▸ hp.1.2.2.1
    rw [uIcc_of_le hLow]
    intro v hv
    have hv' : v ∈ Icc (vCurve d Λ uIn) (vCurve d Λ t) :=
      ⟨(hMono (hu.1.trans_lt (hu.2.trans_lt ht)) (hu.2.trans_lt ht) hu.1).trans hv.1,
        hv.2.trans ((hCurve t) ▸ hp.2)⟩
    simp only [thetaA,hθ hv']
  have hDiff := hΦ₂.differentiableOn (by norm_num)
  have hV : EqOn (partialV T Φ₁) (partialV E Φ₂) T := by
    intro q hq
    exact (DoubleNull.partialV_congr (hEq.mono hTE) hq).trans
      (Model2.partialV_subset hTE hT hq (hDiff q (hTE hq)))
  refine ⟨hEq,?_,hV,?_⟩
  · intro q hq
    exact (DoubleNull.partialU_congr (hEq.mono hTE) hq).trans
      (Model2.partialU_subset hTE hT hq (hDiff q (hTE hq)))
  · intro q hq
    have hVdiff := (DoubleNull.contDiffOn_partialV (n := 1) hΦ₂ hE).differentiableOn
      (by norm_num)
    exact (DoubleNull.partialU_congr hV hq).trans
      (Model2.partialU_subset hTE hT hq (hVdiff q (hTE hq)))

/-- RR-64-A and RR-64-B1, RR64B-CLOSE §3.4. Agreement on the common
clipped Region I carrier identifies the two exact matching traces.
The normal derivatives are transferred through that common carrier
at both closed endpoints. -/
theorem firstStrip_matchingTraces_congr {d Λ uIn t : ℝ}
    (hΛ : Λ < 0) (hd : d ≠ 0) (hIn : uIn ≤ t) (ht : t < 0)
    {I D₁ D₂ : Set (ℝ × ℝ)} {r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (hI : UniqueDiffOn ℝ I) (hs₁ : I ⊆ D₁) (hs₂ : I ⊆ D₂)
    (hCurve : ∀ u ∈ Icc uIn t, (u,vCurve d Λ u) ∈ I)
    (hr : EqOn r₁ r₂ I) (hφ : EqOn φ₁ φ₂ I)
    (hr₁ : DifferentiableOn ℝ r₁ D₁) (hr₂ : DifferentiableOn ℝ r₂ D₂)
    (hφ₁ : DifferentiableOn ℝ φ₁ D₁) (hφ₂ : DifferentiableOn ℝ φ₂ D₂) :
    let θ₁ := fun v => Real.sqrt (r₁ (uCurve d Λ v,v)) *
      partialV D₁ φ₁ (uCurve d Λ v,v)/partialV D₁ r₁ (uCurve d Λ v,v)
    let θ₂ := fun v => Real.sqrt (r₂ (uCurve d Λ v,v)) *
      partialV D₂ φ₂ (uCurve d Λ v,v)/partialV D₂ r₂ (uCurve d Λ v,v)
    EqOn θ₁ θ₂ (Icc (vCurve d Λ uIn) (vCurve d Λ t)) ∧
      EqOn (fun u => φ₁ (u,vCurve d Λ u)) (fun u => φ₂ (u,vCurve d Λ u)) (Icc uIn t) := by
  intro θ₁ θ₂
  refine ⟨?_,fun u hu => hφ (hCurve u hu)⟩
  intro v hv
  have hEnd := Riixi300.xi_vCurve_neg_of_neg hd hΛ ht
  have hv₀ := hv.2.trans_lt hEnd
  have hInverse := Riid288.vCurve_uCurve (sq_pos_of_ne_zero hd) hΛ hv₀
  have hLo := (Riixi300.xi_vCurve_le_iff_le_uCurve hd hΛ (hIn.trans_lt ht) hv₀).1 hv.1
  have hUp := (Riixi300.xi_vCurve_le_iff_le_uCurve hd hΛ
    (Riixi300.xi_uCurve_neg_of_neg hd hΛ hv₀) hEnd).1 (hInverse.symm ▸ hv.2)
  rw [Riid288.uCurve_vCurve (sq_pos_of_ne_zero hd) hΛ ht] at hUp
  have hIv : (uCurve d Λ v,v) ∈ I := by
    simpa only [hInverse] using hCurve (uCurve d Λ v) ⟨hLo,hUp⟩
  have hPart {f₁ f₂ : ℝ × ℝ → ℝ} (hf : EqOn f₁ f₂ I)
      (hf₁ : DifferentiableOn ℝ f₁ D₁) (hf₂ : DifferentiableOn ℝ f₂ D₂) :
      partialV D₁ f₁ (uCurve d Λ v,v) = partialV D₂ f₂ (uCurve d Λ v,v) :=
    (Model2.partialV_subset hs₁ hI hIv (hf₁ _ (hs₁ hIv))).symm.trans
      ((DoubleNull.partialV_congr hf hIv).trans (Model2.partialV_subset hs₂ hI hIv (hf₂ _ (hs₂ hIv))))
  simp only [θ₁,θ₂,hr hIv,hPart hr hr₁ hr₂,hPart hφ hφ₁ hφ₂]

end CriticalCollapse.EpsChainB
