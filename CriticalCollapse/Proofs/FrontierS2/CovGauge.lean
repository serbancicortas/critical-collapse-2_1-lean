module

public import CriticalCollapse.Proofs.FrontierW75.RestrictedDerived
public import CriticalCollapse.Proofs.B0ChainB.SourceExports
public import CriticalCollapse.Proofs.B0ChainC.BackgroundSource
public import CriticalCollapse.Proofs.B0Univ.Background
public import CriticalCollapse.Proofs.FrontierW78.CentreProfile
public import CriticalCollapse.Proofs.CovRootA.SolRestriction

@[expose] public section

namespace CriticalCollapse.FrontierS2

open Set Filter Topology B0 B0x287 B0ChainB CovRootA DoubleNull Elem FrontierBP
open scoped ContDiff
set_option autoImplicit false

/-- Graph node B0-BG: the landed construction
supplies the complete standing background predicate used by the centre
profile, on its original fields and with its original constants. -/
theorem b0Background_sourceAdapter (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar κ C C_I : ℝ,
      0 < U ∧ 0 < Vstar ∧ 0 < κ ∧ 0 < C ∧ 0 < C_I ∧
      ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
        ∃ Ω r φ : ℝ × ℝ → ℝ, IsB0Background n Λ κ C C_I uIn V0 Ω r φ := by
  exact B0ChainC.b0Bg_source n hn Λ hΛ

/-- Graph node COV-GAUGE: the fixed background in the
radius gauge of the cone at `u1`. The cutoff is fixed before the cone. The
gauge sends the truncated paper domain to the model triangle cut off at the
centre endpoint, with classical model fields and the centre proper-time profile. -/
theorem covGauge {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
    {κ C C_I uIn V0 : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hBG : IsB0Background n Λ κ C C_I uIn V0 Ω r φ)
    {Vflat : ℝ} (hVflat : Vflat ∈ Ioo 0 V0)
    {u1 : ℝ} (hu1 : u1 ∈ Ico uIn 0) :
    let F := gaugeF u1 r
    let f := gaugef n u1 r
    let Ψ := gaugePsi n u1 r
    let Vin := b0VGamma n u1
    let vStar := F 0
    let rIn := F Vflat / 2
    let D := gaugeD rIn vStar
    let Ωm := gaugeLapse n u1 V0 Ω r
    let rm := gaugeRadius n u1 V0 r
    let φm := gaugeScalar n u1 V0 r φ
    (IsIncrDiffeoOn 4 F (Function.invFunOn F (Icc Vin Vflat))
        (Icc Vin Vflat) (Icc 0 (2 * rIn)) ∧
      (∀ k : ℕ, 1 ≤ k → IsIncrDiffeoOn k f
        (Function.invFunOn f (Ico u1 0)) (Ico u1 0) (Ico 0 vStar)) ∧
      (∀ u ∈ Ico u1 0, 1 ≤ derivWithin f (Ico u1 0) u) ∧
      derivWithin f (Ico u1 0) u1 = 1) ∧
    (Ψ '' b0P n u1 Vflat = D ∧
      Ψ '' {p ∈ b0P n u1 Vflat | p.1 = u1} = initialCone rIn ∧
      (∀ v ∈ Icc 0 (2 * rIn), rm (0, v) = v / 2) ∧
      Ψ '' B0x287.gammaP n u1 = centerLine ∩ D ∧
      Tendsto (fun u => (f u, F (b0VGamma n u))) (𝓝[<] 0) (𝓝 (vStar, vStar)) ∧
      Ψ '' coneC0minus u1 = {p ∈ D | p.2 = vStar} ∧
      (fun V => (vStar, F V)) '' Icc 0 Vflat =
        {p : ℝ × ℝ | p.1 = vStar ∧ p.2 ∈ Icc vStar (2 * rIn)}) ∧
    (ContDiffOn ℝ 3 Ωm D ∧ ContDiffOn ℝ 3 rm D ∧ ContDiffOn ℝ 3 φm D) ∧
    ∀ s ∈ Ico 0 vStar,
      let u := Function.invFunOn f (Ico u1 0) s
      let τ := ∫ σ in s..vStar, Real.sqrt (Ωm (σ, σ))
      τ = -u ∧ φm (s, s) = -b0c n * Real.log (-u) ∧
        φm (s, s) = -b0c n * Real.log τ ∧
        b0c n ^ 2 = (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) := by
  intro F f Ψ Vin vStar rIn D Ωm rm φm
  have hV0 : 0 < V0 := hVflat.1.trans hVflat.2
  have hSol := covRestrictDerived_sol_of_inputs hn hu1 hV0 hBG.1
  have hExt := B0Univ.b0Extpos_restrict hV0 hBG.1 hBG.2.2.1 hu1
  obtain ⟨⟨hF, hFzero⟩, ⟨hf, hfDeriv, hfInitial, _, _⟩,
    ⟨_, _, hDomain, hCone, hGamma, hEndpoint, hC0minus, hCollapsedCone⟩,
    ⟨hΩ, hr, hφ, hRadius, _⟩⟩ :=
    b0Gauge_fromSolution_of_inputs hn hΛ hu1.2 ⟨hVflat.1, hVflat.2.le⟩ hSol hExt
  change IsIncrDiffeoOn 4 F (Function.invFunOn F (Icc Vin V0))
    (Icc Vin V0) (F '' Icc Vin V0) at hF
  have hVinFlat : Vin < Vflat := (b0Vchart_neg hu1.2).trans hVflat.1
  have hsub : Icc Vin Vflat ⊆ Icc Vin V0 := Icc_subset_Icc_right hVflat.2.le
  have hFderiv (V : ℝ) (hV : V ∈ Icc Vin Vflat) :
      0 < derivWithin F (Icc Vin Vflat) V := by
    rw [((hF.hasDerivWithinAt (by norm_num) (hsub hV)).mono hsub).derivWithin
      (uniqueDiffOn_Icc hVinFlat V hV)]
    exact hF.derivWithin_pos (by norm_num) (hsub hV)
  have hnontrivial : (Icc Vin Vflat).Nontrivial :=
    ⟨Vin, left_mem_Icc.mpr hVinFlat.le, Vflat, right_mem_Icc.mpr hVinFlat.le, hVinFlat.ne⟩
  have hRestrictedF := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos
    ordConnected_Icc hnontrivial (hF.contDiffOn.mono hsub) (by norm_num) hFderiv
  have hImage : F '' Icc Vin Vflat = Icc 0 (2 * rIn) := by
    have hright : F Vflat = 2 * rIn := by dsimp only [rIn]; ring
    rw [(hF.contDiffOn.continuousOn.mono hsub).image_Icc_of_monotoneOn hVinFlat.le
      (hF.strictMonoOn.monotoneOn.mono hsub), show F Vin = 0 from hFzero, hright]
  rw [hImage] at hRestrictedF
  exact ⟨⟨hRestrictedF, hf, hfDeriv, hfInitial⟩,
    ⟨hDomain, hCone, hRadius, hGamma, hEndpoint, hC0minus, hCollapsedCone⟩,
    ⟨hΩ, hr.of_le (by norm_num), hφ⟩,
    FrontierW78.covGaugeCentreProfile hn hΛ hBG hVflat hu1⟩

/-- Graph node COV-GAUGE, applied to the landed
B0-BG construction. Its selected background is shared by all cutoffs and
all later cones, including the original cone. -/
theorem covGauge_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar κ C C_I : ℝ,
      0 < U ∧ 0 < Vstar ∧ 0 < κ ∧ 0 < C ∧ 0 < C_I ∧
      ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
      ∃ Ω r φ : ℝ × ℝ → ℝ, IsB0Background n Λ κ C C_I uIn V0 Ω r φ ∧
      ∀ Vflat ∈ Ioo 0 V0, ∀ u1 ∈ Ico uIn 0,
        let F := gaugeF u1 r
        let f := gaugef n u1 r
        let Ψ := gaugePsi n u1 r
        let Vin := b0VGamma n u1
        let vStar := F 0
        let rIn := F Vflat / 2
        let D := gaugeD rIn vStar
        let Ωm := gaugeLapse n u1 V0 Ω r
        let rm := gaugeRadius n u1 V0 r
        let φm := gaugeScalar n u1 V0 r φ
        (IsIncrDiffeoOn 4 F (Function.invFunOn F (Icc Vin Vflat))
            (Icc Vin Vflat) (Icc 0 (2 * rIn)) ∧
          (∀ k : ℕ, 1 ≤ k → IsIncrDiffeoOn k f
            (Function.invFunOn f (Ico u1 0)) (Ico u1 0) (Ico 0 vStar)) ∧
          (∀ u ∈ Ico u1 0, 1 ≤ derivWithin f (Ico u1 0) u) ∧
          derivWithin f (Ico u1 0) u1 = 1) ∧
        (Ψ '' b0P n u1 Vflat = D ∧
          Ψ '' {p ∈ b0P n u1 Vflat | p.1 = u1} = initialCone rIn ∧
          (∀ v ∈ Icc 0 (2 * rIn), rm (0, v) = v / 2) ∧
          Ψ '' B0x287.gammaP n u1 = centerLine ∩ D ∧
          Tendsto (fun u => (f u, F (b0VGamma n u))) (𝓝[<] 0) (𝓝 (vStar, vStar)) ∧
          Ψ '' coneC0minus u1 = {p ∈ D | p.2 = vStar} ∧
          (fun V => (vStar, F V)) '' Icc 0 Vflat =
            {p : ℝ × ℝ | p.1 = vStar ∧ p.2 ∈ Icc vStar (2 * rIn)}) ∧
        (ContDiffOn ℝ 3 Ωm D ∧ ContDiffOn ℝ 3 rm D ∧ ContDiffOn ℝ 3 φm D) ∧
        ∀ s ∈ Ico 0 vStar,
          let u := Function.invFunOn f (Ico u1 0) s
          let τ := ∫ σ in s..vStar, Real.sqrt (Ωm (σ, σ))
          τ = -u ∧ φm (s, s) = -b0c n * Real.log (-u) ∧
            φm (s, s) = -b0c n * Real.log τ ∧
            b0c n ^ 2 = (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) := by
  obtain ⟨U, Vstar, κ, C, C_I, hU, hVstar, hκ, hC, hCI, hBackground⟩ :=
    b0Background_sourceAdapter n hn Λ hΛ
  refine ⟨U, Vstar, κ, C, C_I, hU, hVstar, hκ, hC, hCI, ?_⟩
  intro uIn V0 huInSmall huIn hV0 hV0Small
  obtain ⟨Ω, r, φ, hBG⟩ := hBackground uIn V0 huInSmall huIn hV0 hV0Small
  exact ⟨Ω, r, φ, hBG, fun _ hVflat _ hu1 => covGauge hn hΛ hBG hVflat hu1⟩

end CriticalCollapse.FrontierS2
