module

public import CriticalCollapse.Proofs.RrChainE.SharpnessRatioTraces

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set DoubleNull Elem NCData Rrx294 RrChainC

/-- Graph node RR-F1-FA (RR-F1-DOWNSTREAM §3.3 and review R1–R3):
the literal radius, mixed radius and weighted scalar bounds used as
denominators in the sharpness test are positive and continuous up to
the terminal outgoing ray on the actual first strip. The curve factor
is the inverse epsilon matching curve in the physical outgoing coordinate. -/
theorem rrF1FA_printedWeights {c Λ eps u : ℝ}
    (hΛ : Λ < 0) (hc : cEps c eps ≠ 0) (he : 0 < eps) (hu : u < uEps eps) :
    let I := Icc (vCurveEps c Λ eps u) (epsilonSeam c Λ eps)
    let U := |u|
    let a := (cEps c eps)^2
    let m := firstStripIndex c eps
    let V := fun v => |firstStripPowerV c eps v|
    let B := fun v => V v^(m-1)*|inverseEpsilonCurve c Λ eps v|^(-(1/2 : ℝ))
    let wr := fun v => U^(2*a+3)+U^(a+2)*B v+V v^(2*m-2)
    let wm := fun v => U^(2*a+2)+B v*U^(a+1)
    let wφ := fun v => U^(2*a+5/2)+V v^(m-2)
    ContinuousOn wr I ∧ ContinuousOn wm I ∧ ContinuousOn wφ I ∧
      ∀ v ∈ I, 0 < wr v ∧ 0 < wm v ∧ 0 < wφ v := by
  intro I U a m V B wr wm wφ
  have huNeg := hu.trans (uEps_neg he)
  have hU : 0 < U := abs_pos.mpr huNeg.ne
  have hn (v : ℝ) (hv : v ∈ I) : v < 0 :=
    hv.2.trans_lt (vCurveEps_neg c Λ eps _ hΛ hc (uEps_neg he))
  have hP : ContinuousOn (firstStripPowerV c eps) I := by
    unfold firstStripPowerV
    exact (continuous_abs.continuousOn.rpow_const
      (fun v hv => Or.inl (abs_ne_zero.mpr (hn v hv).ne))).neg
  have hVnz (v : ℝ) (hv : v ∈ I) : V v ≠ 0 := by
    have hvp := Real.rpow_pos_of_pos (abs_pos.mpr (hn v hv).ne)
      (1/(2*firstStripIndex c eps))
    exact abs_ne_zero.mpr (neg_ne_zero.mpr hvp.ne')
  have hC : ContinuousOn (inverseEpsilonCurve c Λ eps) I := by
    have hcoeff : 0 < curveCoeffEps c Λ eps := by
      unfold curveCoeffEps
      exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
    unfold inverseEpsilonCurve
    exact (((continuous_neg.div_const _).continuousOn.rpow_const
      (fun v hv => Or.inl (div_ne_zero (neg_ne_zero.mpr (hn v hv).ne) hcoeff.ne')))).neg
  have hVp (q : ℝ) : ContinuousOn (fun v => V v^q) I :=
    hP.abs.rpow_const (fun v hv => Or.inl (hVnz v hv))
  have hB : ContinuousOn B I :=
    (hVp (m-1)).mul (hC.abs.rpow_const (fun v hv => Or.inl (abs_ne_zero.mpr
      (rr64bW_inverseCurve hΛ hc (hn v hv)).1.ne)))
  refine ⟨(continuousOn_const.add (hB.const_mul _)).add (hVp _),
    continuousOn_const.add (hB.mul_const _),continuousOn_const.add (hVp _),?_⟩
  intro v _
  have hB0 : 0 ≤ B v := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg (abs_nonneg _) _)
  have hV0 (q : ℝ) : 0 ≤ V v^q := Real.rpow_nonneg (abs_nonneg _) _
  exact ⟨add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hU _)
        (mul_nonneg (Real.rpow_nonneg hU.le _) hB0)) (hV0 _),
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hU _)
      (mul_nonneg hB0 (Real.rpow_nonneg hU.le _)),
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hU _) (hV0 _)⟩

/-- Graph node RR-F1-FA (RR-F1-DOWNSTREAM §3.3 and review R1–R3):
a strict terminal-ray violation of each of the three printed weights
extends to one common point in the open first strip. The incoming
coordinate is kept fixed and the printed weights supply positivity
and continuity at the endpoint. -/
theorem rrF1FA_printedInteriorTransfer {c Λ eps uIn u M : ℝ}
    {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hc : cEps c eps ≠ 0) (he : 0 < eps)
    (huIn : uIn < u) (hu : u < uEps eps)
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D) (hφ : ContDiffOn ℝ 2 φ D)
    (hmap : MapsTo (fun v => (u,firstStripPowerV c eps v))
      (Icc (vCurveEps c Λ eps u) (epsilonSeam c Λ eps)) D) :
    let b := epsilonSeam c Λ eps
    let U := |u|
    let a := (cEps c eps)^2
    let m := firstStripIndex c eps
    let V := fun v => |firstStripPowerV c eps v|
    let B := fun v => V v^(m-1)*|inverseEpsilonCurve c Λ eps v|^(-(1/2 : ℝ))
    let wr := fun v => U^(2*a+3)+U^(a+2)*B v+V v^(2*m-2)
    let wm := fun v => U^(2*a+2)+B v*U^(a+1)
    let wφ := fun v => U^(2*a+5/2)+V v^(m-2)
    let p := fun v => (u,firstStripPowerV c eps v)
    let R := fun v => |partialV D (partialV D r) (p v)|/wr v
    let T := fun v => |partialU D (partialV D (partialV D r)) (p v)|/wm v
    let F := fun v => |Real.sqrt (r (p v))*partialV D (partialV D φ) (p v)|/wφ v
    M < R b → M < T b → M < F b →
      ∃ v, (u,v) ∈ interior (RrChainC.firstStrip c Λ uIn eps) ∧
        M < R v ∧ M < T v ∧ M < F v := by
  intro b U a m V B wr wm wφ p R T F hR hT hF
  obtain ⟨hwr,hwm,hwφ,hpos⟩ := rrF1FA_printedWeights hΛ hc he hu
  have hNeg := uEps_neg he
  have hb : b ∈ Icc (vCurveEps c Λ eps u) b :=
    ⟨(rr64bW_curveStrictMono hΛ hc (hu.trans hNeg).le hNeg.le hu).le,le_rfl⟩
  obtain ⟨hr0,hm0,hφ0⟩ := hpos b hb
  exact rrF1FA_jointInteriorTransfer (M := M) (wr := wr) (wm := wm) (wφ := wφ)
    hΛ hc he huIn hu hD hr hφ hmap (hwr b hb) (hwm b hb) (hwφ b hb)
    hr0.ne' hm0.ne' hφ0.ne' hR hT hF

end CriticalCollapse.RrChainE
