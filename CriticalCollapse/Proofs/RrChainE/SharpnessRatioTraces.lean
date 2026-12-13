module

public import CriticalCollapse.Proofs.RrChainE.SharpnessInterior
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set DoubleNull Elem NCData Rrx294 RrChainC
open scoped Topology

/-- RR-F1-FA (RR-F1-DOWNSTREAM §3.3): the three numerators used in the
strict-failure test are continuous on the closed smooth side supporting
the original-chart solution, including at its terminal edge. -/
theorem rrF1FA_jetContinuity {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D) (hφ : ContDiffOn ℝ 2 φ D) :
    ContinuousOn (partialV D (partialV D r)) D ∧
    ContinuousOn (partialU D (partialV D (partialV D r))) D ∧
    ContinuousOn (fun p => Real.sqrt (r p)*partialV D (partialV D φ) p) D := by
  have hrv := contDiffOn_partialV (n := 2) hr hD
  have hrvv := contDiffOn_partialV (n := 1) hrv hD
  have hruvv := contDiffOn_partialU (n := 0) hrvv hD
  have hφv := contDiffOn_partialV (n := 1) hφ hD
  have hφvv := contDiffOn_partialV (n := 0) hφv hD
  exact ⟨hrvv.continuousOn,hruvv.continuousOn,
    (Real.continuous_sqrt.comp_continuousOn hr.continuousOn).mul hφvv.continuousOn⟩

/-- RR-F1-FA (RR-F1-DOWNSTREAM §3.3 and review R3): strict violations
of the three weighted estimates at one terminal point persist at a
common open-strip point at the same incoming radius. The derivative
numerators are evaluated in the original negative power chart. Its
closed-side regularity yields their continuity from the strip side.
The three continuous nonzero endpoint weights can be the respective
source power-weight sums. -/
theorem rrF1FA_jointInteriorTransfer {c Λ uIn eps u M : ℝ}
    {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ} {wr wm wφ : ℝ → ℝ}
    (hΛ : Λ < 0) (hc : cEps c eps ≠ 0) (he : 0 < eps)
    (huIn : uIn < u) (hu : u < uEps eps)
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D) (hφ : ContDiffOn ℝ 2 φ D)
    (hmap : MapsTo (fun v => (u,firstStripPowerV c eps v))
      (Icc (vCurveEps c Λ eps u) (epsilonSeam c Λ eps)) D) :
    let b := epsilonSeam c Λ eps
    let I := Icc (vCurveEps c Λ eps u) b
    let p := fun v => (u,firstStripPowerV c eps v)
    let R := fun v => |partialV D (partialV D r) (p v)|/wr v
    let T := fun v => |partialU D (partialV D (partialV D r)) (p v)|/wm v
    let F := fun v => |Real.sqrt (r (p v))*partialV D (partialV D φ) (p v)|/wφ v
    ContinuousWithinAt wr I b → ContinuousWithinAt wm I b → ContinuousWithinAt wφ I b →
    wr b ≠ 0 → wm b ≠ 0 → wφ b ≠ 0 →
    M < R b → M < T b → M < F b →
    ∃ v, (u,v) ∈ interior (firstStrip c Λ uIn eps) ∧ M < R v ∧ M < T v ∧ M < F v := by
  intro b I p R T F hwr hwm hwφ hwr0 hwm0 hwφ0 hR hT hF
  have hp : ContinuousOn p I := by
    have hpow : ContinuousOn (firstStripPowerV c eps) I := by
      unfold firstStripPowerV
      apply ContinuousOn.neg
      exact continuous_abs.continuousOn.rpow_const (fun v hv => Or.inl
        (abs_ne_zero.mpr (hv.2.trans_lt
          (vCurveEps_neg c Λ eps _ hΛ hc (uEps_neg he))).ne))
    exact continuousOn_const.prodMk hpow
  have hab : vCurveEps c Λ eps u ≤ b :=
    (rr64bW_curveStrictMono hΛ hc (hu.trans (uEps_neg he)).le
      (uEps_neg he).le hu).le
  have hb : b ∈ I := ⟨hab,le_rfl⟩
  obtain ⟨hcr,hcm,hcφ⟩ := rrF1FA_jetContinuity hD hr hφ
  have hRc : ContinuousWithinAt R I b := ((hcr.comp hp hmap).abs b hb).div hwr hwr0
  have hTc : ContinuousWithinAt T I b := ((hcm.comp hp hmap).abs b hb).div hwm hwm0
  have hFc : ContinuousWithinAt F I b := ((hcφ.comp hp hmap).abs b hb).div hwφ hwφ0
  obtain ⟨v,hv,hlt⟩ := rrF1FA_strictFailureInInterior hΛ hc he huIn hu
    (hRc.min (hTc.min hFc)) (lt_min hR (lt_min hT hF))
  exact ⟨v,hv,(lt_min_iff.mp hlt).1,(lt_min_iff.mp (lt_min_iff.mp hlt).2).1,
    (lt_min_iff.mp (lt_min_iff.mp hlt).2).2⟩

end CriticalCollapse.RrChainE
