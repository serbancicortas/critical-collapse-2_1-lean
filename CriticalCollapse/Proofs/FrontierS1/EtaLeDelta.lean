module

public import CriticalCollapse.Proofs.Tscp231.Contrapositive
public import CriticalCollapse.Proofs.FrontierW81.Cone
public import CriticalCollapse.Proofs.B0ChainC.ConsequencesSource
public import CriticalCollapse.Proofs.B0ChainB.SourceExports
public import CriticalCollapse.Proofs.FrontierW86.Gauge
public import CriticalCollapse.Proofs.FrontierW77.InitialValuesDelta
public import CriticalCollapse.Proofs.BpChainA.ClosedSteps

@[expose] public section

namespace CriticalCollapse.FrontierS1

open Set B0x287 B0ChainB Bpx292 BpChainA BpTsc DoubleNull FrontierBP

set_option autoImplicit false

/-- Graph node BP-BG#eta-le-delta: for the
source region selected by the initial-values step, the background
mass increment satisfies (BG1), including the incoming edge. -/
theorem bpBgEtaLeDeltaSource {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
    {κ C C_I uIn V₀ : ℝ} (huIn : uIn < 0) {Ωb rb φb : ℝ × ℝ → ℝ}
    (hBg : IsB0Background n Λ κ C C_I uIn V₀ Ωb rb φb)
    {Vflat : ℝ} (hVflat : Vflat ∈ Ioc 0 V₀) :
    let R := gaugeF uIn rb Vflat / 2
    let vStar := gaugeF uIn rb 0
    let D₀ := gaugeD R vStar
    let Ω₀ := gaugeLapse n uIn V₀ Ωb rb
    let r₀ := gaugeRadius n uIn V₀ rb
    let E := barD r₀ vStar D₀
    let u₀ := -vStar
    let v₁ := 2 * R - vStar
    let Ω := barO r₀ vStar Ω₀
    let r := barPull r₀ vStar r₀
    let L := |Λ|
    let γ := barG r₀ vStar D₀ Ω₀ r₀
    let s := barS Λ r₀ vStar D₀ Ω₀ r₀
    let a₀ := Ω (u₀, 0)
    let eps₅ := bgEpsilon L a₀
    ∃ vΓ : ℝ, 0 < vΓ ∧
      (∀ v ∈ Icc 0 (min vΓ v₁), γ (u₀, v) ≤ 2 * γ (u₀, 0)) ∧
      let v₀ := bgWidth L a₀ u₀ v₁ vΓ
      let P := backgroundRegion u₀ v₀ eps₅ s
      ∀ q ∈ P,
        bgEta L (hawkingMass Λ E Ω r) r q ≤ bgDelta r q ∧
        bgDelta r q ≤ 200 * q.2 * |q.1| / u₀ ^ 2 := by
  intro R vStar D₀ Ω₀ r₀ E u₀ v₁ Ω r L γ s a₀ eps₅
  obtain ⟨vΓ, hvΓ, hCorner, _, _, hInitial⟩ :=
    FrontierW77.bpBgInitialValuesDelta hn hΛ huIn hBg hVflat
  refine ⟨vΓ, hvΓ, hCorner, ?_⟩
  intro v₀ P
  let φ₀ := initialScalar n uIn V₀ rb φb
  let φ := gaugeScalar n uIn V₀ rb φb
  have hCut := b0Gauge_fromSolution_of_inputs hn hΛ huIn hVflat hBg.1 hBg.2.2.1
  have hvStar : vStar ∈ Ioo 0 (2 * R) := ⟨hCut.2.2.1.1, hCut.2.2.1.2.1⟩
  have hMain := B0ChainC.b0Main_of_inputs hn hΛ huIn hVflat hBg.1 hBg.2.2.1
  have hMax : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω₀ r₀ φ := hMain.2.1
  have hRegular : ∀ p ∈ D₀, 0 < partialV D₀ r₀ p :=
    B0ChainC.b0Notrap_of_inputs hn hΛ huIn hVflat hBg.1 hBg.2.2.1
  have hCone := FrontierW81.bpCone hn hΛ huIn hBg hVflat
  have hConeForBootstrap : ∀ u ∈ Ico 0 vStar,
      hawkingMass Λ D₀ Ω₀ r₀ (u, vStar) < 1 + (-Λ) * r₀ (u, vStar) ^ 2 := by
    simpa only [abs_of_neg hΛ] using hCone.2.2.2
  have hBootstrap := bpBg_bootstrap_of_inputs hΛ hvStar hMax.1 rfl hMain.2.2.1 hRegular
    ⟨hCone.1, hCone.2.1, hCone.2.2.1, hConeForBootstrap⟩ vΓ hvΓ hCorner
  have hBounds : ∀ q ∈ P,
      partialV E r q ≤ Real.exp (-barB Λ r₀ vStar D₀ Ω₀ r₀ (q.1, 0)) ∧
      γ q ≤ 2 * γ (q.1, 0) := by
    simpa only [P, v₀, eps₅, L, a₀, u₀, v₁, s, Ω, r, E, γ, abs_of_neg hΛ,
      barBackgroundRegion, barB, barG, stripB] using hBootstrap
  have hA1 (q : ℝ × ℝ) (hq : q ∈ P) :
      partialV E r q ≤ 100 * Real.exp (-barB Λ r₀ vStar D₀ Ω₀ r₀ (q.1, 0)) := by
    have hExp := Real.exp_pos (-barB Λ r₀ vStar D₀ Ω₀ r₀ (q.1, 0))
    exact (hBounds q hq).1.trans (by linarith only [hExp])
  have hGauge := FrontierW86.bpGauge hn hΛ huIn hBg hVflat
  have hf := hGauge.2.2.2.2.1
  have hDatum : phiLam φ₀ vStar 0 = φ₀ := by funext x; simp [phiLam]
  obtain ⟨_, _, _, hSolution, hMass, _, _, _, _⟩ :=
    hGauge.2.2.2.2.2.1 0 le_rfl D₀ Ω₀ r₀ φ (hDatum.symm ▸ hMax)
  have hA2 (q : ℝ × ℝ) (hq : q ∈ P) : γ q ≤ 100 * γ (q.1, 0) := by
    let u := incomingInverse r₀ vStar q.1
    have hu := hf.mapsTo_inv hq.1
    have hp : (u, vStar) ∈ D₀ := ⟨⟨hu.1, hu.2.le, hvStar.2.le⟩, hu.2⟩
    have hMap : barMap r₀ vStar (u, vStar) = (q.1, 0) :=
      Prod.ext (hf.rightInvOn hq.1) (sub_self vStar)
    have hSign := (hMass (u, vStar) hp le_rfl).2.1
    rw [hMap, sign_pos (hRegular _ hp), sign_eq_one_iff] at hSign
    have hBarPoint : (q.1, 0) ∈ E :=
      ⟨(u, vStar), ⟨hp, (show vStar ≤ (u, vStar).2 from le_rfl)⟩, hMap⟩
    have hΩ : 0 < Ω (q.1, 0) := hSolution.2.2.2.2.2.1 _ hBarPoint
    have hγ : 0 < γ (q.1, 0) := div_pos hΩ hSign
    exact (hBounds q hq).2.trans (by linarith only [hγ])
  have hDelta := (hInitial hA1 hA2).2.2
  have hv₀ : v₀ ≤ v₁ :=
    (bgWidth_bounds (abs_pos.mpr hΛ.ne) hGauge.2.2.2.2.2.2.1
      (neg_neg_iff_pos.mpr hvStar.1) (sub_pos.mpr hvStar.2) hvΓ).2.2.1
  rintro ⟨uBar, vBar⟩ hq
  obtain ⟨hδ₁, hδ₂, hδ₃⟩ := hDelta (uBar, vBar) hq
  refine ⟨?_, hδ₁.trans hδ₂⟩
  have huBar : uBar ∈ Ico u₀ 0 := hq.1
  have hvBar : vBar ∈ Icc 0 v₁ := ⟨hq.2.1.1, hq.2.1.2.trans hv₀⟩
  let u := incomingInverse r₀ vStar uBar
  let v := vBar + vStar
  have hu : u ∈ Ico 0 vStar := hf.mapsTo_inv huBar
  have hvL : vStar ≤ v := by dsimp [v]; linarith only [hvBar.1]
  have hvR : v ≤ 2 * R := by
    have h := hvBar.2
    change vBar ≤ 2 * R - vStar at h
    dsimp [v]
    linarith only [h]
  have hStrip : Ico u vStar ×ˢ Icc vStar v ⊆ D₀ := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact ⟨⟨hu.1.trans hx.1, hx.2.le.trans hy.1, hy.2.trans hvR⟩, hx.2⟩
  have hLine (x : ℝ) (hx : x ∈ Ico u vStar) : (x, vStar) ∈ D₀ :=
    hStrip ⟨hx, le_rfl, hvL⟩
  have hSegment (y : ℝ) (hy : y ∈ Icc vStar v) : (u, y) ∈ D₀ :=
    hStrip ⟨⟨le_rfl, hu.2⟩, hy⟩
  have hp := hSegment v ⟨hvL, le_rfl⟩
  have hp₀ := hLine u ⟨le_rfl, hu.2⟩
  have hMap : barMap r₀ vStar (u, v) = (uBar, vBar) :=
    Prod.ext (hf.rightInvOn huBar) (add_sub_cancel_right vBar vStar)
  have hMap₀ : barMap r₀ vStar (u, vStar) = (uBar, 0) :=
    Prod.ext (hf.rightInvOn huBar) (sub_self vStar)
  have hr : r (uBar, vBar) = r₀ (u, v) := rfl
  have hr₀ : r (uBar, 0) = r₀ (u, vStar) := by simp only [r, barPull, zero_add]; rfl
  have hm : hawkingMass Λ E Ω r (uBar, vBar) = hawkingMass Λ D₀ Ω₀ r₀ (u, v) := by
    rw [← hMap]
    exact (hMass (u, v) hp hvL).1
  have hm₀ : hawkingMass Λ E Ω r (uBar, 0) = hawkingMass Λ D₀ Ω₀ r₀ (u, vStar) := by
    rw [← hMap₀]
    exact (hMass (u, vStar) hp₀ le_rfl).1
  have hWidth : bgDelta r (uBar, vBar) = relativeWidth r₀ u vStar v := by
    simp only [bgDelta, relativeWidth, hr, hr₀]
  have hEta : bgEta L (hawkingMass Λ E Ω r) r (uBar, vBar) = eta Λ D₀ Ω₀ r₀ vStar v u := by
    simp only [bgEta, eta, massDifference, hr, hm, hm₀, L]
  have hRadiusPos := (hCone.1.1 u hu).1
  rw [hEta, hWidth]
  rcases hvBar.1.eq_or_lt with hZero | hPos
  · have hv : v = vStar := by simp [v, ← hZero]
    rw [hv]
    change (hawkingMass Λ D₀ Ω₀ r₀ (u, vStar) - hawkingMass Λ D₀ Ω₀ r₀ (u, vStar)) /
      (|Λ| * r₀ (u, vStar) ^ 2) ≤ r₀ (u, vStar) / r₀ (u, vStar) - 1
    rw [sub_self, zero_div, div_self hRadiusPos.ne', sub_self]
  · have hvStrict : vStar < v := by dsimp [v]; linarith only [hPos]
    have hRadius : DifferentiableOn ℝ r₀ D₀ :=
      hMax.1.2.2.2.2.2.1.2.2.2.1.differentiableOn (by norm_num)
    have hDeriv (y : ℝ) (hy : y ∈ Icc vStar v) :
        HasDerivWithinAt (fun t => r₀ (u, t)) (partialV D₀ r₀ (u, y))
          (Icc vStar v) y := traceV_derivative (hRadius _ (hSegment y hy)) hSegment
    have hCont : ContinuousOn (fun y => r₀ (u, y)) (Icc vStar v) :=
      fun y hy => (hDeriv y hy).continuousWithinAt
    have hMono : StrictMonoOn (fun y => r₀ (u, y)) (Icc vStar v) :=
      strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hCont
        (fun y hy => (hDeriv y (interior_subset hy)).mono interior_subset)
        (fun y hy => hRegular _ (hSegment y (interior_subset hy)))
    have hRadiusLt := hMono ⟨le_rfl, hvL⟩ ⟨hvL, le_rfl⟩ hvStrict
    have hWidthPos : 0 < relativeWidth r₀ u vStar v :=
      sub_pos.mpr ((lt_div_iff₀ hRadiusPos).mpr (by simpa only [one_mul] using hRadiusLt))
    have hSmall : relativeWidth r₀ u vStar v ≤ 1 / 10 := by
      rw [← hWidth]
      exact hδ₁.trans (hδ₂.trans hδ₃)
    exact Tscp231.bpTscp hMax hΛ hu.2 le_rfl hvStrict hvR hLine hp hCone.1.2
      (fun x hx => hCone.2.2.1 x ⟨hu.1.trans hx.1, hx.2⟩)
      (fun y hy => hRegular _ (hSegment y hy)) hStrip
      (fun p hp => hRegular p (hStrip hp)) ⟨hWidthPos, hSmall⟩

/-- Graph node BP-BG#eta-le-delta:
(BG1) for every point of the region formed with a fixed admissible source
corner width. The width has the source dependence on the background. -/
theorem bpBgEtaLeDelta {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
    {κ C C_I uIn V₀ : ℝ} (huIn : uIn < 0) {Ωb rb φb : ℝ × ℝ → ℝ}
    (hBg : IsB0Background n Λ κ C C_I uIn V₀ Ωb rb φb)
    {Vflat : ℝ} (hVflat : Vflat ∈ Ioc 0 V₀) :
    let R := gaugeF uIn rb Vflat / 2
    let vStar := gaugeF uIn rb 0
    let D₀ := gaugeD R vStar
    let Ω₀ := gaugeLapse n uIn V₀ Ωb rb
    let r₀ := gaugeRadius n uIn V₀ rb
    let E := barD r₀ vStar D₀
    let u₀ := -vStar
    let v₁ := 2 * R - vStar
    let Ω := barO r₀ vStar Ω₀
    let r := barPull r₀ vStar r₀
    let L := |Λ|
    let γ := barG r₀ vStar D₀ Ω₀ r₀
    let s := barS Λ r₀ vStar D₀ Ω₀ r₀
    let a₀ := Ω (u₀, 0)
    let eps₅ := bgEpsilon L a₀
    ∀ vΓ : ℝ, 0 < vΓ →
      (∀ v ∈ Icc 0 (min vΓ v₁), γ (u₀, v) ≤ 2 * γ (u₀, 0)) →
      let v₀ := bgWidth L a₀ u₀ v₁ vΓ
      let P := backgroundRegion u₀ v₀ eps₅ s
      ∀ q ∈ P,
        bgEta L (hawkingMass Λ E Ω r) r q ≤ bgDelta r q ∧
        bgDelta r q ≤ 200 * q.2 * |q.1| / u₀ ^ 2 := by
  intro R vStar D₀ Ω₀ r₀ E u₀ v₁ Ω r L γ s a₀ eps₅ vΓ hvΓ hCorner v₀ P
  have hCut := b0Gauge_fromSolution_of_inputs hn hΛ huIn hVflat hBg.1 hBg.2.2.1
  have hvStar : vStar ∈ Ioo 0 (2 * R) := ⟨hCut.2.2.1.1, hCut.2.2.1.2.1⟩
  have hMain := B0ChainC.b0Main_of_inputs hn hΛ huIn hVflat hBg.1 hBg.2.2.1
  have hRegular := B0ChainC.b0Notrap_of_inputs hn hΛ huIn hVflat hBg.1 hBg.2.2.1
  have hCone := FrontierW81.bpCone hn hΛ huIn hBg hVflat
  have hUpper : ∀ u ∈ Ico 0 vStar,
      hawkingMass Λ D₀ Ω₀ r₀ (u, vStar) < 1 + (-Λ) * r₀ (u, vStar) ^ 2 := by
    simpa only [abs_of_neg hΛ] using hCone.2.2.2
  have hEstimate := bpBg_eta_closed_of_inputs hΛ hvStar hMain.2.1.1 rfl hMain.2.2.1
    hRegular ⟨hCone.1, hCone.2.1, hCone.2.2.1, hUpper⟩ vΓ hvΓ hCorner
  simpa only [P, v₀, eps₅, L, a₀, u₀, v₁, s, Ω, r, E, abs_of_neg hΛ, neg_sq,
    barBackgroundRegion] using hEstimate

end CriticalCollapse.FrontierS1
