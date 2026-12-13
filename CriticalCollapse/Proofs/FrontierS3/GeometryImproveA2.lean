module

public import CriticalCollapse.Proofs.FrontierS1.EtaLeDelta
public import CriticalCollapse.Proofs.FrontierW76.Blueshift
public import CriticalCollapse.Proofs.BpMon4.BPMON
public import CriticalCollapse.Proofs.BPIds2.Identities

@[expose] public section

namespace CriticalCollapse.FrontierS3

open Set MeasureTheory B0x287 B0ChainB Bpx292 BpChainA DoubleNull FrontierBP Model2
open scoped ContDiff

set_option autoImplicit false

/-- Graph node BP-BG#geometry-improve-A2:
on the past rectangle of a point of the source region, A1 and A2 yield
the radius and derivative bounds, the improved gamma bound, and the first BG3 estimate. -/
theorem bpBgGeometryImproveA2OfBootstrap {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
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
    let θ := barTheta r₀ vStar D₀ r₀ (gaugeScalar n uIn V₀ rb φb)
    let b := barB Λ r₀ vStar D₀ Ω₀ r₀
    let s := barS Λ r₀ vStar D₀ Ω₀ r₀
    let a₀ := Ω (u₀, 0)
    let eps₅ := bgEpsilon L a₀
    ∀ vΓ : ℝ, 0 < vΓ →
      (∀ v ∈ Icc 0 (min vΓ v₁), γ (u₀, v) ≤ 2 * γ (u₀, 0)) →
      let v₀ := bgWidth L a₀ u₀ v₁ vΓ
      let P := backgroundRegion u₀ v₀ eps₅ s
      ∀ q ∈ P,
        let K := Icc u₀ q.1 ×ˢ Icc 0 q.2
        (∀ p ∈ K, partialV E r p ≤ 100 * Real.exp (-b (p.1, 0))) →
        (∀ p ∈ K, γ p ≤ 100 * γ (p.1, 0)) →
        (|q.1| / 2 ≤ r q ∧ r q ≤ |q.1|) ∧
        (1 / 2 ≤ |partialU E r q| ∧ |partialU E r q| ≤ 1) ∧
        (Real.log (γ q / γ (q.1, 0)) ≤ 20000 * L * |u₀| * a₀ * q.2 ∧
          20000 * L * |u₀| * a₀ * q.2 ≤ 1 / 2) ∧
        (γ (q.1, 0) ≤ γ q ∧ γ q ≤ Real.exp (1 / 2) * γ (q.1, 0)) ∧
        (∫ v in 0..q.2, θ (q.1, v) ^ 2 * partialV E r (q.1, v)) ≤
          10000 * L * q.2 * |q.1| * Real.exp (-b (q.1, 0)) * γ (q.1, 0) := by
  intro R vStar D₀ Ω₀ r₀ E u₀ v₁ Ω r L γ θ b s a₀ eps₅ vΓ hvΓ hCorner v₀ P q hq K A1 A2
  let φ₀ := initialScalar n uIn V₀ rb φb
  let φm := gaugeScalar n uIn V₀ rb φb
  let φ := barPull r₀ vStar φm
  let m := hawkingMass Λ E Ω r
  let I := Ico u₀ 0
  let J := Icc 0 v₁
  let Φ := barMap r₀ vStar
  have hCut := b0Gauge_fromSolution_of_inputs hn hΛ huIn hVflat hBg.1 hBg.2.2.1
  have hu₀ : u₀ < 0 := neg_neg_iff_pos.mpr hCut.2.2.1.1
  have hv₁ : 0 < v₁ := sub_pos.mpr hCut.2.2.1.2.1
  have hMax : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω₀ r₀ φm :=
    (B0ChainC.b0Main_of_inputs hn hΛ huIn hVflat hBg.1 hBg.2.2.1).2.1
  have hDatum : phiLam φ₀ vStar 0 = φ₀ := by funext t; simp [phiLam]
  have hGauge := FrontierW86.bpGauge hn hΛ huIn hBg hVflat
  have hf := hGauge.2.2.2.2.1
  obtain ⟨_, _, _, hSolution, hCov, _, hIncoming, _, _⟩ :=
    hGauge.2.2.2.2.2.1 0 le_rfl D₀ Ω₀ r₀ φm (hDatum.symm ▸ hMax)
  change IsDoubleNullSolution 3 Λ E Ω r φ at hSolution
  have hLift {u v : ℝ} (hu : u ∈ Ico 0 vStar) (hv : v ∈ J) :
      (u, v + vStar) ∈ D₀ := by
    exact ⟨⟨hu.1, by linarith [hu.2, hv.1], by linarith [hv.2]⟩, hu.2⟩
  have hMap {u v : ℝ} (hu : u ∈ I) :
      Φ (incomingInverse r₀ vStar u, v + vStar) = (u, v) :=
    Prod.ext (hf.rightInvOn hu) (add_sub_cancel_right v vStar)
  have hRect : E = I ×ˢ J := by
    ext p
    constructor
    · rintro ⟨p, ⟨hp, hv⟩, rfl⟩
      exact ⟨hf.mapsTo ⟨hp.1.1, hp.2⟩, sub_nonneg.mpr hv,
        sub_le_sub_right hp.1.2.2 _⟩
    · intro hp
      refine ⟨(incomingInverse r₀ vStar p.1, p.2 + vStar),
        ⟨hLift (hf.mapsTo_inv hp.1) hp.2, ?_⟩, hMap hp.1⟩
      change vStar ≤ p.2 + vStar
      linarith [hp.2.1]
  have hClosure {p : ℝ × ℝ} (hp : p ∈ E) : p ∈ closure (interior E) := by
    rw [hRect] at hp ⊢
    exact strip_mem_closure_interior hu₀ hv₁ hp
  have hBS := FrontierW76.bpBs hn hΛ huIn hBg hVflat
  have hReg (p : ℝ × ℝ) (hp : p ∈ E) : 0 < partialV E r p := by
    rw [hBS.2.2.2.1 p hp]
    positivity
  have ha₀ : 0 < a₀ := hBS.1
  have hLap : Real.exp (-b (q.1, 0)) * γ (q.1, 0) ≤ 2 * a₀ :=
    (hBS.2.2.2.2.1.2 q.1 hq.1).2
  have hDecay := hBS.2.2.2.2.2.1.2.2
  have hL : 0 < L := abs_pos.mpr hΛ.ne
  obtain ⟨_, _, hWidth, hWidthRadius, hWidthLog, _⟩ := bgWidth_bounds hL ha₀ hu₀ hv₁ hvΓ
  have hToE : K ⊆ E := by
    intro p hp
    rw [hRect]
    exact ⟨⟨hp.1.1, hp.1.2.trans_lt hq.1.2⟩, hp.2.1, hp.2.2.trans (hq.2.1.2.trans hWidth)⟩
  have hqE : q ∈ E := hToE ⟨⟨hq.1.1, le_rfl⟩, hq.2.1.1, le_rfl⟩
  have hSeg {p : ℝ × ℝ} (hp : p ∈ K) (v : ℝ) (hv : v ∈ Icc 0 p.2) : (p.1, v) ∈ K :=
    ⟨hp.1, hv.1, hv.2.trans hp.2.2⟩
  have hqSeg (v : ℝ) (hv : v ∈ Icc 0 q.2) : (q.1, v) ∈ K := ⟨⟨hq.1.1, le_rfl⟩, hv⟩
  have hqSegE (v : ℝ) (hv : v ∈ Icc 0 q.2) : (q.1, v) ∈ E := hToE (hqSeg v hv)
  have hqSegFTC : ∀ v ∈ uIcc 0 q.2, (q.1, v) ∈ E := by
    rw [uIcc_of_le hq.2.1.1]
    exact hqSegE
  have hr₂ : ContDiffOn ℝ 2 r E := hSolution.2.2.2.1.of_le (by norm_num)
  have hr₁ : ContDiffOn ℝ 1 r E := hr₂.of_le (by norm_num)
  have hdu₁ : ContDiffOn ℝ 1 (partialU E r) E := contDiffOn_partialU hr₂ hSolution.2.1
  have hdv₁ : ContDiffOn ℝ 1 (partialV E r) E := contDiffOn_partialV hr₂ hSolution.2.1
  have hγpos (p : ℝ × ℝ) (hp : p ∈ E) : 0 < γ p :=
    div_pos (hSolution.2.2.2.2.2.1 p hp) (hReg p hp)
  have hγ₀ := hγpos _ (hqSegE 0 ⟨le_rfl, hq.2.1.1⟩)
  have hΩγ (p : ℝ × ℝ) (hp : p ∈ E) : γ p * partialV E r p = Ω p :=
    div_mul_cancel₀ _ (hReg p hp).ne'
  have hRadiusAndDelta (p : ℝ × ℝ) (hp : p ∈ K) :
      (|p.1| / 2 ≤ r p ∧ r p ≤ |p.1|) ∧
      bgDelta r p ≤ 200 * Real.exp (-b (p.1, 0)) * p.2 / |p.1| := by
    have hu : p.1 ∈ I := ⟨hp.1.1, hp.1.2.trans_lt hq.1.2⟩
    have hnorm : r (p.1, 0) = |p.1| / 2 := by
      rw [abs_of_neg hu.2]
      linarith only [hIncoming p.1 hu]
    have htrace (v : ℝ) (hv : v ∈ Icc 0 p.2) : (p.1, v) ∈ E := hToE (hSeg hp v hv)
    have hLower : |p.1| / 2 ≤ r p := by
      rw [← hnorm]
      exact Bp225.outgoing_ge hSolution.2.1 hr₁ hp.2.1 htrace
        (fun v hv => (hReg _ (htrace v hv)).le)
    have hFTC := Energy2.integral_partialV_segment hSolution.2.1 hr₁
      (a := 0) (b := p.2) (u := p.1) (by simpa only [uIcc_of_le hp.2.1] using htrace)
    have hc := hdv₁.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn htrace
    have hIntegral := intervalIntegral.integral_mono_on hp.2.1
      (hc.intervalIntegrable_of_Icc (μ := volume) hp.2.1)
      ((continuousOn_const (c := 100 * Real.exp (-b (p.1, 0)))).intervalIntegrable_of_Icc
        (μ := volume) hp.2.1) (fun v hv => A1 _ (hSeg hp v hv))
    change (∫ v in 0..p.2, partialV E r (p.1, v)) ≤
      ∫ _ in 0..p.2, 100 * Real.exp (-b (p.1, 0)) at hIntegral
    rw [hFTC, hnorm] at hIntegral
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hIntegral
    have hInc : r p - |p.1| / 2 ≤ 100 * Real.exp (-b (p.1, 0)) * p.2 := by
      simpa only [mul_comm p.2] using hIntegral
    have hδ := bg_delta_chain hu hp.2.1 (hp.2.2.trans (hq.2.1.2.trans hWidthRadius))
      hInc (hDecay p.1 hu)
    have hdiv := (div_le_iff₀ (half_pos (abs_pos.mpr hu.2.ne))).mp
      (show r p / (|p.1| / 2) ≤ 11 / 10 by linarith only [hδ.1.trans (hδ.2.1.trans hδ.2.2)])
    exact ⟨⟨hLower, by linarith only [hdiv, abs_nonneg p.1]⟩,
      by simpa only [bgDelta, hnorm] using hδ.1⟩
  have hRadius (p : ℝ × ℝ) (hp : p ∈ K) : |p.1| / 2 ≤ r p ∧ r p ≤ |p.1| :=
    (hRadiusAndDelta p hp).1
  have hqK : q ∈ K := ⟨⟨hq.1.1, le_rfl⟩, hq.2.1.1, le_rfl⟩
  have hNormDu : partialU E r (q.1, 0) = -1 / 2 := by
    rw [hRect]
    exact normalized_incoming_du hv₁.le (hRect ▸ hSolution)
      (fun u hu => by linarith only [hIncoming u hu]) hq.1
  have hWave (v : ℝ) (hv : v ∈ Icc 0 q.2) :
      partialV E (partialU E r) (q.1, v) = -(L / 2) * r (q.1, v) * Ω (q.1, v) := by
    have hp := hqSegE v hv
    rw [← partialU_partialV_comm hr₂ hSolution.2.1 hp (hClosure hp),
      BPIds2.bpIds_waveRadius_of_nonpos (solution_two_of_three hSolution) hΛ.le hp (hReg _ hp).ne']
    change -(L / 2) * r (q.1, v) * γ (q.1, v) * partialV E r (q.1, v) = _
    rw [mul_assoc, hΩγ _ hp]
  have hDu (v : ℝ) (hv : v ∈ Icc 0 q.2) : partialU E r (q.1, v) ≤ -1 / 2 := by
    rw [← hNormDu]
    exact BpTsc.outgoing_le hSolution.2.1 hdu₁ hv.1
      (fun t ht => hqSegE t ⟨ht.1, ht.2.trans hv.2⟩) (fun t ht => by
        have ht' : t ∈ Icc 0 q.2 := ⟨ht.1, ht.2.trans hv.2⟩
        have hr : 0 ≤ r (q.1, t) := by
          linarith only [(hRadius _ (hqSeg t ht')).1, abs_nonneg q.1]
        rw [hWave t ht', neg_mul, neg_mul]
        exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (div_nonneg hL.le (by norm_num)) hr)
          (hSolution.2.2.2.2.2.1 _ (hqSegE t ht')).le))
  have hDuQ := hDu q.2 ⟨hq.2.1.1, le_rfl⟩
  have habs : |q.1| ≤ |u₀| := by
    rw [abs_of_neg hq.1.2, abs_of_neg hu₀]
    exact neg_le_neg hq.1.1
  have hu₀abs := abs_pos.mpr hu₀.ne
  have hSmall : 20000 * L * |u₀| * a₀ * q.2 ≤ 1 / 2 := by
    have h := (le_div_iff₀ (show 0 < 40000 * L * a₀ * |u₀| by positivity)).mp
      (hq.2.1.2.trans hWidthLog)
    nlinarith only [h]
  have hDuUpper : |partialU E r q| ≤ 1 := by
    have hpoint (v : ℝ) (hv : v ∈ Icc 0 q.2) :
        -partialV E (partialU E r) (q.1, v) ≤ 10000 * L * |u₀| * a₀ := by
      have hp := hqSegE v hv
      have hΩBound : Ω (q.1, v) ≤ (100 * γ (q.1, 0)) * (100 * Real.exp (-b (q.1, 0))) := by
        rw [← hΩγ _ hp]
        exact mul_le_mul (A2 _ (hqSeg v hv)) (A1 _ (hqSeg v hv)) (hReg _ hp).le (by positivity)
      rw [hWave v hv]
      calc
        _ = (L / 2) * r (q.1, v) * Ω (q.1, v) := by ring
        _ ≤ (L / 2) * |q.1| * ((100 * γ (q.1, 0)) * (100 * Real.exp (-b (q.1, 0)))) := by
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (hRadius _ (hqSeg v hv)).2 (div_nonneg hL.le (by norm_num)))
            hΩBound (hSolution.2.2.2.2.2.1 _ hp).le (by positivity)
        _ = (5000 * L * |q.1|) * (Real.exp (-b (q.1, 0)) * γ (q.1, 0)) := by ring
        _ ≤ (5000 * L * |u₀|) * (2 * a₀) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left habs (by positivity)) hLap
            (mul_nonneg (Real.exp_pos _).le hγ₀.le) (by positivity)
        _ = _ := by ring
    have hdc := (contDiffOn_partialV (n := 0) hdu₁ hSolution.2.1).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hqSegE
    have hIntegral := intervalIntegral.integral_mono_on hq.2.1.1
      (hdc.neg.intervalIntegrable_of_Icc (μ := volume) hq.2.1.1)
      ((continuousOn_const (c := 10000 * L * |u₀| * a₀)).intervalIntegrable_of_Icc
        (μ := volume) hq.2.1.1) hpoint
    change (∫ v in 0..q.2, -partialV E (partialU E r) (q.1, v)) ≤
      ∫ _ in 0..q.2, 10000 * L * |u₀| * a₀ at hIntegral
    rw [intervalIntegral.integral_neg, Energy2.integral_partialV_segment hSolution.2.1 hdu₁
      hqSegFTC, hNormDu] at hIntegral
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hIntegral
    rw [abs_of_nonpos (hDuQ.trans (by norm_num))]
    nlinarith only [hIntegral, hSmall]
  -- The logarithmic flux identity and the mass quotient are both used on the same segment.
  have hγ₁ : ContDiffOn ℝ 1 γ E :=
    (hSolution.2.2.1.of_le (by norm_num)).div hdv₁ (fun p hp => (hReg p hp).ne')
  have hlog₁ : ContDiffOn ℝ 1 (fun p => Real.log (γ p)) E :=
    hγ₁.log (fun p hp => (hγpos p hp).ne')
  have hm₁ : ContDiffOn ℝ 1 m E := mass_regular_solution hSolution
  have hLogFTC : (∫ v in 0..q.2, partialV E (fun p => Real.log (γ p)) (q.1, v)) =
      Real.log (γ q / γ (q.1, 0)) := by
    rw [Energy2.integral_partialV_segment hSolution.2.1 hlog₁ hqSegFTC,
      Real.log_div (hγpos q hqE).ne' hγ₀.ne']
  have hIds (v : ℝ) (hv : v ∈ Icc 0 q.2) :=
    BPIds2.bpIds_massAndDvLogGamma (solution_two_of_three hSolution) (hqSegE v hv)
      (hClosure (hqSegE v hv)) (hReg _ (hqSegE v hv)).ne'
      (show 0 ≤ r (q.1, v) by linarith only [(hRadius _ (hqSeg v hv)).1, abs_nonneg q.1])
  have hEnergyEq : (∫ v in 0..q.2, θ (q.1, v) ^ 2 * partialV E r (q.1, v)) =
      Real.log (γ q / γ (q.1, 0)) := by
    rw [← hLogFTC]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hq.2.1.1] at hv
    exact ((hIds v hv).2.1.trans (hIds v hv).2.2).symm
  have hFluxNonneg (v : ℝ) (hv : v ∈ Icc 0 q.2) : 0 ≤ partialV E m (q.1, v) := by
    have Ωpos := hSolution.2.2.2.2.2.1 _ (hqSegE v hv)
    have hr : 0 ≤ r (q.1, v) := by linarith only [(hRadius _ (hqSeg v hv)).1, abs_nonneg q.1]
    change 0 ≤ partialV E (fun p => hawkingMass Λ E Ω r p) (q.1, v)
    rw [(hIds v hv).1.1]
    have hdu : partialU E r (q.1, v) ≤ 0 := (hDu v hv).trans (by norm_num)
    have hcoef : 0 ≤ -4 * (Ω (q.1, v))⁻¹ * partialU E r (q.1, v) :=
      mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
        (inv_nonneg.mpr Ωpos.le)) hdu
    exact mul_nonneg (mul_nonneg hcoef hr) (sq_nonneg _)
  have hFlux (v : ℝ) (hv : v ∈ Icc 0 q.2) :
      partialV E (fun p => Real.log (γ p)) (q.1, v) ≤
        (50 * γ (q.1, 0)) * partialV E m (q.1, v) := by
    have hdu := hDu v hv
    have hden : 2 ≤ -4 * partialU E r (q.1, v) := by linarith only [hdu]
    have hp := hqSegE v hv
    change partialV E (fun p => Real.log (renormLapse E Ω r p)) (q.1, v) ≤ _
    rw [(hIds v hv).2.1, BPIds2.bpIds_massQuotient_of_du_ne (solution_two_of_three hSolution)
      hp (hClosure hp) (hReg _ hp).ne' (by linarith only [hdu])]
    change γ (q.1, v) * partialV E m (q.1, v) / (-4 * partialU E r (q.1, v)) ≤ _
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hden)).mpr
    calc
      γ (q.1, v) * partialV E m (q.1, v) ≤ (100 * γ (q.1, 0)) * partialV E m (q.1, v) :=
        mul_le_mul_of_nonneg_right (A2 (q.1, v) (hqSeg v hv)) (hFluxNonneg v hv)
      _ = ((50 * γ (q.1, 0)) * partialV E m (q.1, v)) * 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hden
        (mul_nonneg (mul_nonneg (by norm_num) hγ₀.le) (hFluxNonneg v hv))
  have hLogMass : Real.log (γ q / γ (q.1, 0)) ≤ (50 * γ (q.1, 0)) * (m q - m (q.1, 0)) := by
    have hLogdc := (contDiffOn_partialV (n := 0) hlog₁ hSolution.2.1).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hqSegE
    have hMassdc := (contDiffOn_partialV (n := 0) hm₁ hSolution.2.1).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hqSegE
    have h := intervalIntegral.integral_mono_on hq.2.1.1
      (hLogdc.intervalIntegrable_of_Icc (μ := volume) hq.2.1.1)
      ((hMassdc.const_mul (50 * γ (q.1, 0))).intervalIntegrable_of_Icc (μ := volume) hq.2.1.1) hFlux
    change (∫ v in 0..q.2, partialV E (fun p => Real.log (γ p)) (q.1, v)) ≤
      ∫ v in 0..q.2, (50 * γ (q.1, 0)) * partialV E m (q.1, v) at h
    rw [hLogFTC, intervalIntegral.integral_const_mul,
      Energy2.integral_partialV_segment hSolution.2.1 hm₁ hqSegFTC] at h
    exact h
  have hRadiusQ := hRadius q hqK
  have hPosRadius : 0 < r q := (half_pos (abs_pos.mpr hq.1.2.ne)).trans_le hRadiusQ.1
  have hη := (FrontierS1.bpBgEtaLeDelta hn hΛ huIn hBg hVflat vΓ hvΓ hCorner q hq).1
  have hMassBound : m q - m (q.1, 0) ≤ bgDelta r q * (L * r q ^ 2) :=
    (div_le_iff₀ (mul_pos hL (sq_pos_of_pos hPosRadius))).mp hη
  have hδ := (hRadiusAndDelta q hqK).2
  have hEnergy : Real.log (γ q / γ (q.1, 0)) ≤
      10000 * L * q.2 * |q.1| * Real.exp (-b (q.1, 0)) * γ (q.1, 0) := by
    have hv : 0 ≤ q.2 := hq.2.1.1
    have hu : |q.1| ≠ 0 := (abs_pos.mpr hq.1.2.ne).ne'
    calc
      _ ≤ (50 * γ (q.1, 0)) * (bgDelta r q * (L * r q ^ 2)) :=
        hLogMass.trans (mul_le_mul_of_nonneg_left hMassBound (by positivity))
      _ ≤ (50 * γ (q.1, 0)) *
          ((200 * Real.exp (-b (q.1, 0)) * q.2 / |q.1|) * (L * |q.1| ^ 2)) := by
        have hr2 := (sq_le_sq₀ hPosRadius.le (abs_nonneg _)).mpr hRadiusQ.2
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hδ (mul_le_mul_of_nonneg_left hr2 hL.le) (by positivity) (by positivity))
          (by positivity)
      _ = _ := by field_simp; ring
  have hLog : Real.log (γ q / γ (q.1, 0)) ≤ 20000 * L * |u₀| * a₀ * q.2 := by
    have hv : 0 ≤ q.2 := hq.2.1.1
    calc
      _ ≤ _ := hEnergy
      _ = (10000 * L * q.2 * |q.1|) * (Real.exp (-b (q.1, 0)) * γ (q.1, 0)) := by ring
      _ ≤ (10000 * L * q.2 * |u₀|) * (2 * a₀) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left habs (by positivity)) hLap
          (mul_nonneg (Real.exp_pos _).le hγ₀.le) (by positivity)
      _ = _ := by ring
  -- Apply BP-MON in the model gauge and cancel the common incoming gauge derivative.
  let u := incomingInverse r₀ vStar q.1
  have hu : u ∈ Ico 0 vStar := hf.mapsTo_inv hq.1
  have hv : q.2 ∈ J := ⟨hq.2.1.1, hq.2.1.2.trans hWidth⟩
  have hModelZero := hLift hu (show (0 : ℝ) ∈ J from ⟨le_rfl, hv₁.le⟩)
  have hModelEnd := hLift hu hv
  have hModelReg := B0ChainC.b0Notrap_of_inputs hn hΛ huIn hVflat hBg.1 hBg.2.2.1
  have hMon := (BpMon4.bpMon_amended hMax.1 hΛ).2.2.2.2 u vStar (q.2 + vStar)
    (by linarith only [hv.1]) (fun t ht => by
      have hp : (u, t) ∈ D₀ := ⟨⟨hu.1, hu.2.le.trans ht.1, by linarith [ht.2, hv.2]⟩, hu.2⟩
      exact ⟨hp, hModelReg _ hp⟩)
  have hCovZero := (hCov _ hModelZero (show vStar ≤ 0 + vStar by simp)).2.2.2
  have hCovEnd := (hCov _ hModelEnd (by linarith only [hv.1])).2.2.2
  change γ (Φ (u, 0 + vStar)) * derivWithin (incomingGauge r₀ vStar) (Ico 0 vStar) u =
    renormLapse D₀ Ω₀ r₀ (u, 0 + vStar) at hCovZero
  change γ (Φ (u, q.2 + vStar)) * derivWithin (incomingGauge r₀ vStar) (Ico 0 vStar) u =
    renormLapse D₀ Ω₀ r₀ (u, q.2 + vStar) at hCovEnd
  rw [hMap hq.1] at hCovZero hCovEnd
  rw [zero_add] at hCovZero
  have hγLower : γ (q.1, 0) ≤ γ q := by
    have h := hMon.2
    rw [← hCovZero, ← hCovEnd] at h
    exact le_of_mul_le_mul_right h (hf.derivWithin_pos (by norm_num) hu)
  refine ⟨hRadiusQ, ⟨?_, hDuUpper⟩, ⟨hLog, hSmall⟩, ⟨hγLower, ?_⟩, hEnergyEq.le.trans hEnergy⟩
  · rw [abs_of_nonpos (hDuQ.trans (by norm_num))]
    linarith only [hDuQ]
  · have h := Real.exp_le_exp.mpr (hLog.trans hSmall)
    rw [Real.exp_log (div_pos (hγpos q hqE) hγ₀)] at h
    exact (div_le_iff₀ hγ₀).mp h

/-- Graph node BP-BG#geometry-improve-A2:
the bootstrap geometry, logarithmic lapse bound, BG2, and the first BG3
estimate, with the intermediate geometry bounds listed in the graph interface. -/
theorem bpBgGeometryImproveA2 {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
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
    let θ := barTheta r₀ vStar D₀ r₀ (gaugeScalar n uIn V₀ rb φb)
    let b := barB Λ r₀ vStar D₀ Ω₀ r₀
    let s := barS Λ r₀ vStar D₀ Ω₀ r₀
    let a₀ := Ω (u₀, 0)
    let eps₅ := bgEpsilon L a₀
    ∀ vΓ : ℝ, 0 < vΓ →
      (∀ v ∈ Icc 0 (min vΓ v₁), γ (u₀, v) ≤ 2 * γ (u₀, 0)) →
      let v₀ := bgWidth L a₀ u₀ v₁ vΓ
      let P := backgroundRegion u₀ v₀ eps₅ s
      ∀ q ∈ P,
        let K := Icc u₀ q.1 ×ˢ Icc 0 q.2
        (∀ p ∈ K, partialV E r p ≤ 100 * Real.exp (-b (p.1, 0))) →
        (∀ p ∈ K, γ p ≤ 100 * γ (p.1, 0)) →
        (∀ p ∈ K, 1 / 2 ≤ |partialU E r p|) →
        (∀ p ∈ K, r p ≤ |p.1|) →
        (|q.1| / 2 ≤ r q ∧ r q ≤ |q.1|) ∧
        (1 / 2 ≤ |partialU E r q| ∧ |partialU E r q| ≤ 1) ∧
        (Real.log (γ q / γ (q.1, 0)) ≤ 20000 * L * |u₀| * a₀ * q.2 ∧
          20000 * L * |u₀| * a₀ * q.2 ≤ 1 / 2) ∧
        (γ (q.1, 0) ≤ γ q ∧ γ q ≤ Real.exp (1 / 2) * γ (q.1, 0)) ∧
        (∫ v in 0..q.2, θ (q.1, v) ^ 2 * partialV E r (q.1, v)) ≤
          10000 * L * q.2 * |q.1| * Real.exp (-b (q.1, 0)) * γ (q.1, 0) := by
  intro R vStar D₀ Ω₀ r₀ E u₀ v₁ Ω r L γ θ b s a₀ eps₅ vΓ hvΓ hCorner v₀ P q hq K A1 A2
    _hDuLower _hRadiusUpper
  exact bpBgGeometryImproveA2OfBootstrap hn hΛ huIn hBg hVflat vΓ hvΓ hCorner q hq A1 A2

end CriticalCollapse.FrontierS3
