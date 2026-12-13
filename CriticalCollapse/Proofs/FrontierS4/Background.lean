module

public import CriticalCollapse.Proofs.Skel.BP_BG
import CriticalCollapse.Proofs.B0ChainB.SourceExports
import CriticalCollapse.Proofs.BpChainA.BoxBootstrap
import CriticalCollapse.Proofs.BpChainA.ClosedSteps
import CriticalCollapse.Proofs.BpChainA.ModelContext
import CriticalCollapse.Proofs.FrontierS1.EtaLeDeltaNode
import CriticalCollapse.Proofs.FrontierS3.GeometryImproveA2
import CriticalCollapse.Proofs.FrontierW77.InitialValuesDelta
import CriticalCollapse.Proofs.FrontierW79.BackgroundBounds

@[expose] public section

namespace CriticalCollapse.FrontierS4

open Set MeasureTheory B0x287 B0ChainB Bpx292 BpChainA DoubleNull FrontierBP Model2

set_option autoImplicit false

/-- Graph node BP-BG: the fixed bar-gauge
background obeys all five bounds throughout the source region. -/
theorem bpBg : CriticalCollapse.Skel.BP_BG := by
  intro n hn Λ hΛ κ C C_I uIn V₀ huIn Ωb rb φb hBg Vflat hVflat
    R vStar D₀ Ω₀ r₀ E u₀ v₁ Ω r L γ b s a₀ eps₅ vΓ hvΓ hEdge v₀ P φ θ m
  let T := Ico u₀ 0 ×ˢ Icc 0 v₁
  have hCut := b0Gauge_fromSolution_of_inputs hn hΛ huIn hVflat hBg.1 hBg.2.2.1
  have hvStar : vStar ∈ Ioo 0 (2 * R) := ⟨hCut.2.2.1.1, hCut.2.2.1.2.1⟩
  have hu₀ : u₀ < 0 := neg_neg_iff_pos.mpr hvStar.1
  have hv₁ : 0 < v₁ := sub_pos.mpr hvStar.2
  have hDev := b0Dev_fromSolution_of_inputs hn hΛ huIn hVflat hBg.1 hBg.2.2.1
  have hAllMax := b0Allmax_fromSolution_of_inputs hn hΛ huIn hVflat hBg.1 hBg.2.2.1
  have hRegularModel := B0ChainC.b0Notrap_of_inputs hn hΛ huIn hVflat hBg.1 hBg.2.2.1
  have hCone := FrontierW81.bpCone hn hΛ huIn hBg hVflat
  have hConeUpper : ∀ u ∈ Ico 0 vStar,
      hawkingMass Λ D₀ Ω₀ r₀ (u, vStar) < 1 + (-Λ) * r₀ (u, vStar) ^ 2 := by
    simpa only [abs_of_neg hΛ] using hCone.2.2.2
  obtain ⟨hRect, _, hStripSolution, hStripRegular, hIncoming, _, hMassIncoming⟩ :=
    bg_model_context_of_inputs hΛ hvStar hDev rfl hAllMax hRegularModel
      ⟨hCone.1, hCone.2.1, hCone.2.2.1, hConeUpper⟩
  have hDomain : E = T := hRect
  have hSolution : IsDoubleNullSolution 3 Λ E Ω r φ := hDomain.symm ▸ hStripSolution
  have hRegular : ∀ p ∈ E, 0 < partialV E r p := hDomain.symm ▸ hStripRegular
  have hStripGeometry :=
    bs_strip_geometry hΛ hu₀ hv₁ hStripSolution hStripRegular hIncoming hMassIncoming
  have hDu : ∀ p ∈ E, 1 / 2 ≤ |partialU E r p| := by
    rw [hDomain]
    intro p hp
    have h := (hStripGeometry p hp).2.2.1
    rw [abs_of_nonpos (h.trans (by norm_num))]
    linarith only [h]

  have hBS := FrontierW76.bpBs hn hΛ huIn hBg hVflat
  have hL : 0 < L := abs_pos.mpr hΛ.ne
  obtain ⟨hv₀, _, hv₀Strip, hv₀Small, _, _⟩ := bgWidth_bounds hL hBS.1 hu₀ hv₁ hvΓ
  obtain ⟨_, _, _, hEpsilon, _, _⟩ :=
    FrontierW77.bpBgInitialValuesDelta hn hΛ huIn hBg hVflat
  have hTransport : ∀ p ∈ E, partialV E r p = (1 / 2) * Real.exp (-b p) := hBS.2.2.2.1
  have hsMono : MonotoneOn s (Ico u₀ 0) := hBS.2.2.2.2.2.2.2.1
  have hsNonneg (u : ℝ) (hu : u ∈ Ico u₀ 0) : 0 ≤ s u := by
    have hsStart : s u₀ = 0 := by simp [s, u₀, barS]
    rw [← hsStart]
    exact hsMono ⟨le_rfl, hu₀⟩ hu hu.1
  have hInDomain (p : ℝ × ℝ) (hp : p ∈ P) : p ∈ E :=
    hDomain.symm ▸ (show p ∈ T from ⟨hp.1, hp.2.1.1, hp.2.1.2.trans hv₀Strip⟩)
  have hBase (u : ℝ) (hu : u ∈ Ico u₀ 0) : (u, (0 : ℝ)) ∈ E :=
    hDomain.symm ▸ (show (u, (0 : ℝ)) ∈ T from ⟨hu, le_rfl, hv₁.le⟩)
  have hPast (p : ℝ × ℝ) (hp : p ∈ P) :
      Icc u₀ p.1 ×ˢ Icc 0 p.2 ⊆ P := by
    intro z hz
    exact bg_region_past hsMono hsNonneg hp
      ⟨⟨hz.1.1, hz.1.2.trans_lt hp.1.2⟩, hz.2.1, hz.2.2.trans hp.2.1.2⟩
      ⟨hz.1.2, hz.2.2⟩
  obtain ⟨vΓEta, _, _, hEtaSelected⟩ := FrontierS1.bpBgEtaLeDeltaNode hn hΛ huIn hBg hVflat
  have hEta (p : ℝ × ℝ) (hp : p ∈ P) :
      bgEta L m r p ≤ bgDelta r p ∧ bgDelta r p ≤ 200 * p.2 * |p.1| / u₀ ^ 2 := by
    -- The node supplies BG1 for one width. The skeleton also allows larger widths.
    by_cases hpSelected : p ∈ backgroundRegion u₀ (bgWidth L a₀ u₀ v₁ vΓEta) eps₅ s
    · exact hEtaSelected p hpSelected
    · have hEtaFull := bpBg_eta_closed_of_inputs hΛ hvStar hDev rfl hAllMax hRegularModel
        ⟨hCone.1, hCone.2.1, hCone.2.2.1, hConeUpper⟩ vΓ hvΓ hEdge
      simpa only [P, v₀, eps₅, L, a₀, u₀, v₁, s, Ω, r, E, m, abs_of_neg hΛ, neg_sq,
        barBackgroundRegion] using hEtaFull p (by
          simpa only [P, v₀, eps₅, L, a₀, u₀, v₁, s, Ω, abs_of_neg hΛ,
            barBackgroundRegion] using hp)
  have hRadius (p : ℝ × ℝ) (hp : p ∈ P) : r p ≤ |p.1| := by
    have huAbs : |p.1| ≤ |u₀| := by
      rw [abs_of_neg hp.1.2, abs_of_neg hu₀]
      exact neg_le_neg hp.1.1
    have hSmall : 200 * p.2 * |p.1| / u₀ ^ 2 ≤ 1 / 10 := by
      apply (div_le_iff₀ (sq_pos_of_ne_zero hu₀.ne)).mpr
      have h := mul_le_mul (hp.2.1.2.trans hv₀Small) huAbs (abs_nonneg _) (by positivity)
      nlinarith only [h, sq_abs u₀]
    have hNorm : r (p.1, 0) = |p.1| / 2 := by
      rw [abs_of_neg hp.1.2]
      exact hIncoming p.1 hp.1
    have hDelta := (hEta p hp).2.trans hSmall
    change r p / r (p.1, 0) - 1 ≤ 1 / 10 at hDelta
    rw [hNorm] at hDelta
    have h := (div_le_iff₀ (half_pos (abs_pos.mpr hp.1.2.ne))).mp
      (show r p / (|p.1| / 2) ≤ 11 / 10 by linarith only [hDelta])
    linarith only [h, abs_nonneg p.1]

  -- Every localized rectangle uses the same pointwise improvement on its past.
  let Q := localBackgroundRegion u₀ v₀ eps₅ s
  have hQsubset (U V : ℝ) : Q U V ⊆ P :=
    fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.1⟩
  have hGeometry (U V : ℝ)
      (hA1 : ∀ p ∈ Q U V, partialV E r p ≤ 100 * Real.exp (-b (p.1, 0)))
      (hA2 : ∀ p ∈ Q U V, γ p ≤ 100 * γ (p.1, 0))
      (p : ℝ × ℝ) (hp : p ∈ Q U V) :=
    let hpP := hQsubset U V hp
    have hPastQ : Icc u₀ p.1 ×ˢ Icc 0 p.2 ⊆ Q U V := by
      intro z hz
      have hzP := hPast p hpP hz
      exact ⟨hzP.1, hzP.2.1, hzP.2.2, hz.1.2.trans hp.2.2.2.1, hz.2.2.trans hp.2.2.2.2⟩
    FrontierS3.bpBgGeometryImproveA2 hn hΛ huIn hBg hVflat vΓ hvΓ hEdge p hpP
      (fun z hz => hA1 z (hPastQ hz)) (fun z hz => hA2 z (hPastQ hz))
      (fun z hz => hDu z (hInDomain z (hPast p hpP hz)))
      (fun z hz => hRadius z (hPast p hpP hz))
  have hImproveA1 (U V : ℝ)
      (hA1 : ∀ p ∈ Q U V, partialV E r p ≤ 100 * Real.exp (-b (p.1, 0)))
      (hA2 : ∀ p ∈ Q U V, γ p ≤ 100 * γ (p.1, 0))
      (p : ℝ × ℝ) (hp : p ∈ Q U V) :=
    have hSmall : p.2 * s p.1 ≤ eps₅ * Real.sqrt p.2 := calc
      _ = (Real.sqrt p.2 * s p.1) * Real.sqrt p.2 := by
        rw [mul_right_comm, Real.mul_self_sqrt hp.2.1.1]
      _ ≤ _ := mul_le_mul_of_nonneg_right hp.2.2.1 (Real.sqrt_nonneg _)
    FrontierW79.bpBgImproveA1 hn hΛ huIn hBg hVflat vΓ hvΓ hEdge U V
      (hGeometry U V hA1 hA2) p hp hSmall

  have hr₁ : ContDiffOn ℝ 1 r E := hSolution.2.2.2.1.of_le (by norm_num)
  have hdvCont : ContinuousOn (partialV E r) E :=
    (contDiffOn_partialV (n := 0) hr₁ hSolution.2.1).continuousOn
  have hγPos (p : ℝ × ℝ) (hp : p ∈ E) : 0 < γ p :=
    div_pos (hSolution.2.2.2.2.2.1 p hp) (hRegular p hp)
  have hγCont : ContinuousOn γ E :=
    hSolution.2.2.1.continuousOn.div hdvCont (fun p hp => (hRegular p hp).ne')
  have hExp (u : ℝ) (hu : u ∈ Ico u₀ 0) :
      2 * partialV E r (u, 0) = Real.exp (-b (u, 0)) := by
    rw [hTransport (u, 0) (hBase u hu)]
    ring
  have hExpHalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h := Real.exp_le_exp.mpr (show (1 / 2 : ℝ) ≤ Real.log 2 by
      linarith [Real.log_two_gt_d9])
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using h

  -- Normalize the bootstrap inequalities by their positive incoming traces.
  let f (p : ℝ × ℝ) := partialV E r p / (2 * partialV E r (p.1, 0))
  let g (p : ℝ × ℝ) := γ p / γ (p.1, 0)
  have hBaseMap : MapsTo (fun p : ℝ × ℝ => (p.1, (0 : ℝ))) E E := fun p hp =>
    hBase p.1 (show p ∈ T from hDomain ▸ hp).1
  have hBaseCont : Continuous (fun p : ℝ × ℝ => (p.1, (0 : ℝ))) :=
    continuous_fst.prodMk continuous_const
  have hfCont : ContinuousOn f E :=
    hdvCont.div ((hdvCont.comp hBaseCont.continuousOn hBaseMap).const_mul 2)
      (fun p hp => (mul_pos (by norm_num) (hRegular _ (hBaseMap hp))).ne')
  have hgCont : ContinuousOn g E :=
    hγCont.div (hγCont.comp hBaseCont.continuousOn hBaseMap)
      (fun p hp => (hγPos _ (hBaseMap hp)).ne')
  have hCornerP : (u₀, (0 : ℝ)) ∈ P := by
    refine ⟨⟨le_rfl, hu₀⟩, ⟨le_rfl, hv₀.le⟩, ?_⟩
    simpa only [Real.sqrt_zero, zero_mul] using hEpsilon.le
  have hCorner := hInDomain _ hCornerP
  have hStart : f (u₀, 0) ≤ 100 ∧ g (u₀, 0) ≤ 100 := by
    dsimp only [f, g]
    have hdv := hRegular _ hCorner
    constructor
    · apply (div_le_iff₀ (mul_pos (by norm_num) hdv)).mpr
      nlinarith only [hdv]
    · rw [div_self (hγPos _ hCorner).ne']
      norm_num
  have hfLe (p : ℝ × ℝ) (hp : p ∈ P) (c : ℝ) :
      f p ≤ c ↔ partialV E r p ≤ c * Real.exp (-b (p.1, 0)) := by
    unfold f
    rw [div_le_iff₀ (mul_pos (by norm_num) (hRegular _ (hBase p.1 hp.1))), hExp p.1 hp.1]
  have hgLe (p : ℝ × ℝ) (hp : p ∈ P) (c : ℝ) :
      g p ≤ c ↔ γ p ≤ c * γ (p.1, 0) :=
    div_le_iff₀ (hγPos _ (hBase p.1 hp.1))
  have hBootstrap (q : ℝ × ℝ) (hq : q ∈ P) :
      partialV E r q ≤ Real.exp (-b (q.1, 0)) ∧ γ q ≤ 2 * γ (q.1, 0) := by
    have hBoxE : Icc u₀ q.1 ×ˢ Icc 0 q.2 ⊆ E :=
      fun p hp => hInDomain p (hPast q hq hp)
    have hClose := bg_box_bootstrap hq.1.1 hq.2.1.1
      (hfCont.mono hBoxE) (hgCont.mono hBoxE) hStart (by
        intro U hU V hV hBoot
        have hA1 (p : ℝ × ℝ) (hp : p ∈ Q U V) := (hfLe p (hQsubset U V hp) 100).mp
          (hBoot p ⟨⟨hp.1.1, hp.2.2.2.1⟩, hp.2.1.1, hp.2.2.2.2⟩).1
        have hA2 (p : ℝ × ℝ) (hp : p ∈ Q U V) := (hgLe p (hQsubset U V hp) 100).mp
          (hBoot p ⟨⟨hp.1.1, hp.2.2.2.1⟩, hp.2.1.1, hp.2.2.2.2⟩).2
        intro p hp
        have hpP := hPast q hq ⟨⟨hp.1.1, hp.1.2.trans hU.2⟩, hp.2.1, hp.2.2.trans hV.2⟩
        have hpQ : p ∈ Q U V := ⟨hpP.1, hpP.2.1, hpP.2.2, hp.1.2, hp.2.2⟩
        have hA1new := hImproveA1 U V hA1 hA2 p hpQ
        have hA2new := (hGeometry U V hA1 hA2 p hpQ).2.2.2.1.2
        refine ⟨(hfLe p hpP 1).mpr ?_, (hgLe p hpP 2).mpr ?_⟩
        · simpa only [one_mul] using hA1new.2.2.2.2
        · exact hA2new.trans (mul_le_mul_of_nonneg_right hExpHalf (hγPos _ (hBase p.1 hpP.1)).le))
    obtain ⟨hf, hg⟩ := hClose q ⟨⟨hq.1.1, le_rfl⟩, hq.2.1.1, le_rfl⟩
    exact ⟨by simpa only [one_mul] using (hfLe q hq 1).mp hf, (hgLe q hq 2).mp hg⟩

  have hA1 (p : ℝ × ℝ) (hp : p ∈ P) : partialV E r p ≤ 100 * Real.exp (-b (p.1, 0)) :=
    (hBootstrap p hp).1.trans (by nlinarith only [Real.exp_pos (-b (p.1, 0))])
  have hA2 (p : ℝ × ℝ) (hp : p ∈ P) : γ p ≤ 100 * γ (p.1, 0) :=
    (hBootstrap p hp).2.trans (by nlinarith only [hγPos _ (hBase p.1 hp.1)])
  have hGeo (p : ℝ × ℝ) (hp : p ∈ P) := hGeometry p.1 p.2
    (fun z hz => hA1 z (hQsubset _ _ hz)) (fun z hz => hA2 z (hQsubset _ _ hz))
    p (show p ∈ Q p.1 p.2 from ⟨hp.1, hp.2.1, hp.2.2, le_rfl, le_rfl⟩)
  have hBG0b (p : ℝ × ℝ) (hp : p ∈ P) :
      |b p - b (p.1, 0)| ≤ Real.log 2 ∧
        Real.exp (-b (p.1, 0)) / 4 ≤ partialV E r p ∧
        partialV E r p ≤ Real.exp (-b (p.1, 0)) := by
    obtain ⟨hInc, hBound, _, hLower, hUpper⟩ := hImproveA1 p.1 p.2
      (fun z hz => hA1 z (hQsubset _ _ hz)) (fun z hz => hA2 z (hQsubset _ _ hz))
      p (show p ∈ Q p.1 p.2 from ⟨hp.1, hp.2.1, hp.2.2, le_rfl, le_rfl⟩)
    exact ⟨hInc.trans hBound, hLower, hUpper⟩
  intro q hq
  have hSlice : OrdConnected {t : ℝ | (t, q.2) ∈ P} := by
    constructor
    intro x hx z hz t ht
    exact bg_region_past hsMono hsNonneg (show (z, q.2) ∈ P from hz)
      ⟨⟨hx.1.1.trans ht.1, ht.2.trans_lt hz.1.2⟩, hz.2.1⟩ ⟨ht.2, le_rfl⟩
  have hEnergy := FrontierW79.bpBgBg4EnergyBound hn hΛ huIn hBg hVflat vΓ hvΓ hEdge
    hGeo hBG0b hEta q hq hSlice
  obtain ⟨hRadiusBounds, hDuBounds, _, hGammaBounds, hWeighted⟩ := hGeo q hq
  refine ⟨⟨hRadiusBounds, hDuBounds, hBG0b q hq⟩, hEta q hq, hGammaBounds,
    ⟨hWeighted, ?_⟩, hEnergy.2.2.2.2⟩

  -- Remove the outgoing radius weight using the sharp lower bound along the segment.
  have hφ₁ : ContDiffOn ℝ 1 φ E := hSolution.2.2.2.2.1.of_le (by norm_num)
  have hφvCont := (contDiffOn_partialV (n := 0) hφ₁ hSolution.2.1).continuousOn
  have hθCont : ContinuousOn θ E :=
    (hr₁.continuousOn.sqrt.mul hφvCont).div hdvCont (fun p hp => (hRegular p hp).ne')
  have hSeg (v : ℝ) (hv : v ∈ Icc 0 q.2) : (q.1, v) ∈ P :=
    hPast q hq ⟨⟨hq.1.1, le_rfl⟩, hv⟩
  have hSegE : MapsTo (fun v : ℝ => (q.1, v)) (Icc 0 q.2) E :=
    fun v hv => hInDomain _ (hSeg v hv)
  have hSegCont : Continuous (fun v : ℝ => (q.1, v)) := continuous_const.prodMk continuous_id
  have hθSq := (hθCont.comp hSegCont.continuousOn hSegE).pow 2
  have hDvr := hdvCont.comp hSegCont.continuousOn hSegE
  let c := Real.exp (-b (q.1, 0)) / 4
  have hComparison := intervalIntegral.integral_mono_on hq.2.1.1
    ((hθSq.const_mul c).intervalIntegrable_of_Icc (μ := volume) hq.2.1.1)
    ((hθSq.mul hDvr).intervalIntegrable_of_Icc (μ := volume) hq.2.1.1)
    (fun v hv => by
      change c * θ (q.1, v) ^ 2 ≤ θ (q.1, v) ^ 2 * partialV E r (q.1, v)
      rw [mul_comm c]
      exact mul_le_mul_of_nonneg_left (hBG0b _ (hSeg v hv)).2.1 (sq_nonneg _))
  change (∫ v in 0..q.2, c * θ (q.1, v) ^ 2) ≤
    ∫ v in 0..q.2, θ (q.1, v) ^ 2 * partialV E r (q.1, v) at hComparison
  rw [intervalIntegral.integral_const_mul] at hComparison
  have hBound := hComparison.trans hWeighted
  have hScale : 10000 * L * q.2 * |q.1| * Real.exp (-b (q.1, 0)) * γ (q.1, 0) =
      c * (40000 * L * q.2 * |q.1| * γ (q.1, 0)) := by
    dsimp only [c]
    ring
  rw [hScale] at hBound
  exact (mul_le_mul_iff_right₀ (div_pos (Real.exp_pos _) (by norm_num))).mp hBound

end CriticalCollapse.FrontierS4
