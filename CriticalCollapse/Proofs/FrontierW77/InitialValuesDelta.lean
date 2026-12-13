module

public import CriticalCollapse.Proofs.FrontierW76.Blueshift
public import CriticalCollapse.Proofs.FrontierW86.Gauge
public import CriticalCollapse.Proofs.BpChainA.BackgroundAlgebra
public import CriticalCollapse.Proofs.BpChainA.Bootstrap
public import CriticalCollapse.Proofs.BpChainA.Corner

@[expose] public section

namespace CriticalCollapse.FrontierW77

open Set Filter Topology MeasureTheory B0 B0x287 B0ChainB Bpx292 BpChainA DoubleNull FrontierBP

set_option autoImplicit false

/-- Graph node BP-BG#initial-values-delta:
the incoming gauge diffeomorphism identifies the exterior domain with the source strip. -/
private theorem barStrip_eq {R vStar : ℝ} {r₀ : ℝ × ℝ → ℝ}
    (hf : IsIncrDiffeoOn 4 (incomingGauge r₀ vStar) (incomingInverse r₀ vStar)
      (Ico 0 vStar) (Ico (-vStar) 0)) :
    barD r₀ vStar (gaugeD R vStar) = Ico (-vStar) 0 ×ˢ Icc 0 (2 * R - vStar) := by
  ext q
  constructor
  · rintro ⟨p, ⟨hp, hv⟩, rfl⟩
    change vStar ≤ p.2 at hv
    exact ⟨hf.mapsTo ⟨hp.1.1, hp.2⟩, sub_nonneg.mpr hv, sub_le_sub_right hp.1.2.2 _⟩
  · intro hq
    let u := incomingInverse r₀ vStar q.1
    have hu : u ∈ Ico 0 vStar := hf.mapsTo_inv hq.1
    refine ⟨(u, q.2 + vStar), ⟨⟨⟨hu.1, ?_, ?_⟩, hu.2⟩, ?_⟩, ?_⟩
    · linarith [hu.2, hq.2.1]
    · linarith [hq.2.2]
    · change vStar ≤ q.2 + vStar
      linarith [hq.2.1]
    · exact Prod.ext (hf.rightInvOn hq.1) (add_sub_cancel_right q.2 vStar)

/-- Graph node BP-BG#initial-values-delta:
choose the background corner width, obtain the two initial cone estimates, and
integrate the source bootstrap bound to obtain the three relative radius bounds.
The equality to one half is on the outgoing cone. -/
theorem bpBgInitialValuesDelta {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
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
    let b := barB Λ r₀ vStar D₀ Ω₀ r₀
    let s := barS Λ r₀ vStar D₀ Ω₀ r₀
    let a₀ := Ω (u₀, 0)
    let eps₅ := bgEpsilon L a₀
    ∃ vΓ : ℝ, 0 < vΓ ∧
      (∀ v ∈ Icc 0 (min vΓ v₁), γ (u₀, v) ≤ 2 * γ (u₀, 0)) ∧
      let v₀ := bgWidth L a₀ u₀ v₁ vΓ
      let P := backgroundRegion u₀ v₀ eps₅ s
      0 < eps₅ ∧ 0 < v₀ ∧
      ((∀ q ∈ P, partialV E r q ≤ 100 * Real.exp (-b (q.1, 0))) →
        (∀ q ∈ P, γ q ≤ 100 * γ (q.1, 0)) →
        (∀ q ∈ P, (q.2 = 0 ∨ q.1 = u₀) → partialV E r q ≤ Real.exp (-b (q.1, 0))) ∧
        (∀ v ∈ Icc 0 v₀, partialV E r (u₀, v) = 1 / 2 ∧ γ (u₀, v) ≤ 2 * γ (u₀, 0)) ∧
        ∀ q ∈ P, bgDelta r q ≤ 200 * Real.exp (-b (q.1, 0)) * q.2 / |q.1| ∧
          200 * Real.exp (-b (q.1, 0)) * q.2 / |q.1| ≤ 200 * q.2 * |q.1| / u₀ ^ 2 ∧
          200 * q.2 * |q.1| / u₀ ^ 2 ≤ 1 / 10) := by
  intro R vStar D₀ Ω₀ r₀ E u₀ v₁ Ω r L γ b s a₀ eps₅
  let φ₀ := initialScalar n uIn V₀ rb φb
  let φ := gaugeScalar n uIn V₀ rb φb
  let I := Ico u₀ 0
  let J := Icc 0 v₁
  have hCut := b0Gauge_fromSolution_of_inputs hn hΛ huIn hVflat hBg.1 hBg.2.2.1
  have hu₀ : u₀ < 0 := neg_neg_iff_pos.mpr hCut.2.2.1.1
  have hv₁ : 0 < v₁ := sub_pos.mpr hCut.2.2.1.2.1
  have hMax : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω₀ r₀ φ :=
    (B0ChainC.b0Main_of_inputs hn hΛ huIn hVflat hBg.1 hBg.2.2.1).2.1
  have hDatum : phiLam φ₀ vStar 0 = φ₀ := by funext t; simp [phiLam]
  have hGauge := FrontierW86.bpGauge hn hΛ huIn hBg hVflat
  have hRect : E = I ×ˢ J := barStrip_eq hGauge.2.2.2.2.1
  obtain ⟨_, _, _, hSolution, _, _, hIncoming, _, hOutgoing⟩ :=
    hGauge.2.2.2.2.2.1 0 le_rfl D₀ Ω₀ r₀ φ (hDatum.symm ▸ hMax)
  change IsDoubleNullSolution 3 Λ E Ω r (barPull r₀ vStar φ) at hSolution
  have hBS := FrontierW76.bpBs hn hΛ huIn hBg hVflat
  have hTransport : ∀ q ∈ E, partialV E r q = (1 / 2) * Real.exp (-b q) :=
    hBS.2.2.2.1
  have hRegular : ∀ q ∈ E, 0 < partialV E r q := by
    intro q hq
    rw [hTransport q hq]
    positivity
  have hOutRadius (v : ℝ) (hv : v ∈ J) : r (u₀, v) = (v - u₀) / 2 := by
    linarith only [hOutgoing v hv]
  have hOutDeriv (v : ℝ) (hv : v ∈ J) : partialV E r (u₀, v) = 1 / 2 := by
    rw [hRect]
    exact normalized_outgoing_dv hu₀ hv₁ (hRect ▸ hSolution) hOutRadius hv
  obtain ⟨vΓ, hvΓ, hCorner⟩ :=
    bg_corner_width hu₀ hv₁ (hRect ▸ hSolution) (hRect ▸ hRegular)
  have hCornerBar : ∀ v ∈ Icc 0 (min vΓ v₁), γ (u₀, v) ≤ 2 * γ (u₀, 0) := by
    change ∀ v ∈ Icc 0 (min vΓ v₁), Model2.renormLapse E Ω r (u₀, v) ≤
      2 * Model2.renormLapse E Ω r (u₀, 0)
    rw [hRect]
    exact hCorner
  have ha₀ : 0 < a₀ := hBS.1
  have hL : 0 < L := abs_pos.mpr hΛ.ne
  refine ⟨vΓ, hvΓ, hCornerBar, ?_⟩
  intro v₀ P
  obtain ⟨hv₀, _, hOutgoingWidth, hSmallWidth, _, hGammaWidth⟩ :=
    bgWidth_bounds hL ha₀ hu₀ hv₁ hvΓ
  refine ⟨bgEpsilon_pos hL ha₀, hv₀, ?_⟩
  intro hA1 _hA2
  refine ⟨?_, ?_, ?_⟩
  · intro q hq hEdge
    have hqJ : q.2 ∈ J := ⟨hq.2.1.1, hq.2.1.2.trans hOutgoingWidth⟩
    have hqE : q ∈ E := hRect.symm ▸ ⟨hq.1, hqJ⟩
    rcases hEdge with hIn | hOut
    · have hExp := Real.exp_pos (-b (q.1, 0))
      rw [hTransport q hqE, show q = (q.1, 0) from Prod.ext rfl hIn]
      linarith
    · have hqEq : q = (u₀, q.2) := Prod.ext hOut rfl
      have hZero : b (u₀, 0) = 0 := by simp [b, u₀, barB]
      calc
        partialV E r q = 1 / 2 := (congrArg (partialV E r) hqEq).trans (hOutDeriv q.2 hqJ)
        _ ≤ Real.exp (-b (q.1, 0)) := by rw [hOut, hZero, neg_zero, Real.exp_zero]; norm_num
  · intro v hv
    exact ⟨hOutDeriv v ⟨hv.1, hv.2.trans hOutgoingWidth⟩,
      hCornerBar v ⟨hv.1, hv.2.trans (le_min hGammaWidth hOutgoingWidth)⟩⟩
  · intro q hq
    have hMonotone : MonotoneOn s I := hBS.2.2.2.2.2.2.2.1
    have hNonneg (u : ℝ) (hu : u ∈ I) : 0 ≤ s u := by
      have hZero : s u₀ = 0 := by simp [s, u₀, barS]
      rw [← hZero]
      exact hMonotone ⟨le_rfl, hu₀⟩ hu hu.1
    have hSegP (v : ℝ) (hv : v ∈ Icc 0 q.2) : (q.1, v) ∈ P :=
      bg_region_past hMonotone hNonneg hq ⟨hq.1, hv.1, hv.2.trans hq.2.1.2⟩ ⟨le_rfl, hv.2⟩
    have hSeg (v : ℝ) (hv : v ∈ Icc 0 q.2) : (q.1, v) ∈ E := by
      rw [hRect]
      exact ⟨hq.1, hv.1, hv.2.trans (hq.2.1.2.trans hOutgoingWidth)⟩
    have hRadius : ContDiffOn ℝ 1 r E := hSolution.2.2.2.1.of_le (by norm_num)
    have hDeriv := (contDiffOn_partialV (n := 0) hRadius hSolution.2.1).continuousOn
    have hCont : ContinuousOn (fun v => partialV E r (q.1, v)) (Icc 0 q.2) :=
      hDeriv.comp (continuous_const.prodMk continuous_id).continuousOn hSeg
    have hFTC := Energy2.integral_partialV_segment hSolution.2.1 hRadius
      (a := 0) (b := q.2) (u := q.1) (by simpa only [uIcc_of_le hq.2.1.1] using hSeg)
    have hIntegral := intervalIntegral.integral_mono_on hq.2.1.1
      (hCont.intervalIntegrable_of_Icc (μ := volume) hq.2.1.1)
      ((continuousOn_const (c := 100 * Real.exp (-b (q.1, 0)))).intervalIntegrable_of_Icc
        (μ := volume) hq.2.1.1) (fun v hv => hA1 (q.1, v) (hSegP v hv))
    have hInRadius : r (q.1, 0) = |q.1| / 2 := by
      rw [abs_of_neg hq.1.2]
      linarith only [hIncoming q.1 hq.1]
    rw [hFTC, hInRadius] at hIntegral
    have hIncrement : r q - |q.1| / 2 ≤ 100 * Real.exp (-b (q.1, 0)) * q.2 := by
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hIntegral
    simpa only [bgDelta, hInRadius] using
      bg_delta_chain hq.1 hq.2.1.1 (hq.2.1.2.trans hSmallWidth) hIncrement
        (hBS.2.2.2.2.2.1.2.2 q.1 hq.1)

/-- Graph node BP-BG#initial-values-delta: the literal
union-wide equality to one half fails on the incoming cone at its midpoint.
The point belongs to every source background region with positive cutoffs. -/
theorem bpBgInitialValuesDelta_literalObstruction {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
    {κ C C_I uIn V₀ : ℝ} (huIn : uIn < 0) {Ωb rb φb : ℝ × ℝ → ℝ}
    (hBg : IsB0Background n Λ κ C C_I uIn V₀ Ωb rb φb)
    {Vflat : ℝ} (hVflat : Vflat ∈ Ioc 0 V₀) :
    let R := gaugeF uIn rb Vflat / 2
    let vStar := gaugeF uIn rb 0
    let D₀ := gaugeD R vStar
    let r₀ := gaugeRadius n uIn V₀ rb
    let E := barD r₀ vStar D₀
    let u₀ := -vStar
    let r := barPull r₀ vStar r₀
    let q : ℝ × ℝ := (u₀ / 2, 0)
    q ∈ E ∧ q.2 = 0 ∧ partialV E r q < 1 / 2 ∧
    ∀ (v₀ eps₅ : ℝ), 0 ≤ v₀ → 0 ≤ eps₅ → ∀ s : ℝ → ℝ, q ∈ backgroundRegion u₀ v₀ eps₅ s := by
  intro R vStar D₀ r₀ E u₀ r q
  have hCut := b0Gauge_fromSolution_of_inputs hn hΛ huIn hVflat hBg.1 hBg.2.2.1
  have hu₀ : u₀ < 0 := neg_neg_iff_pos.mpr hCut.2.2.1.1
  have hMid : u₀ / 2 ∈ Ico u₀ 0 := ⟨by linarith, by linarith⟩
  have hGauge := FrontierW86.bpGauge hn hΛ huIn hBg hVflat
  have hRect : E = Ico u₀ 0 ×ˢ Icc 0 (2 * R - vStar) := barStrip_eq hGauge.2.2.2.2.1
  have hq : q ∈ E := hRect.symm ▸ ⟨hMid, le_rfl, sub_nonneg.mpr hCut.2.2.1.2.1.le⟩
  refine ⟨hq, rfl, ?_, ?_⟩
  · have hBS := FrontierW76.bpBs hn hΛ huIn hBg hVflat
    have hExact := hBS.2.2.2.1 q hq
    have hDecay := hBS.2.2.2.2.2.1.2.2 (u₀ / 2) hMid
    have hRatio : u₀ / 2 / u₀ = 1 / 2 := by field_simp [hu₀.ne]
    rw [hRatio] at hDecay
    rw [hExact]
    linarith only [hDecay]
  · intro v₀ eps₅ hv₀ hEps s
    exact ⟨hMid, ⟨le_rfl, hv₀⟩, by simpa [q] using hEps⟩

end CriticalCollapse.FrontierW77
