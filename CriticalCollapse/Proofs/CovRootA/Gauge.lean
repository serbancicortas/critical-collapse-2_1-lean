module

public import CriticalCollapse.Proofs.B0x287.Gauge
public import CriticalCollapse.Proofs.Elem.B0Par

@[expose] public section

namespace CriticalCollapse.CovRootA

open Set Filter Topology B0 B0x287 DoubleNull Elem

/-- Graph node COV-GAUGE: restrict the full outgoing
radius diffeomorphism to the fixed interior cutoff and assemble its cone, centre,
model regularity, and proper-time clauses. All predecessor conclusions are direct
premises; no local result predicate is introduced. -/
theorem covGauge_of_inputs {n : ℕ} {uIn0 u1 V0 Vflat : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hu1 : u1 ∈ Ico uIn0 0)
    (hVflat : Vflat ∈ Ioo 0 V0)
    (hB0GAUGEFfDiffeo :
      let F := gaugeF u1 r
      let f := gaugef n u1 r
      let Vin := b0VGamma n u1
      ContDiffOn ℝ 4 F (Icc Vin V0) ∧
      (∀ V ∈ Icc Vin V0,
        derivWithin F (Icc Vin V0) V = 2 * partialV (b0P n u1 V0) r (u1, V) ∧
          0 < derivWithin F (Icc Vin V0) V) ∧
      F Vin = 0 ∧
      (∀ k : ℕ, ContDiffOn ℝ k f (Ico u1 0)) ∧
      (∀ u ∈ Ico u1 0, 1 ≤ derivWithin f (Ico u1 0) u) ∧
      derivWithin f (Ico u1 0) u1 = 1 ∧
      Tendsto f (𝓝[<] 0) (𝓝 (F 0)) ∧
      Tendsto (derivWithin f (Ico u1 0)) (𝓝[<] 0) atTop)
    (hB0GAUGE :
    let F := gaugeF u1 r
    let f := gaugef n u1 r
    let Ψ := gaugePsi n u1 r
    let Vin := b0VGamma n u1
    let vStar := F 0
    let rIn := F Vflat / 2
    let D := gaugeD rIn vStar
    IsIncrDiffeoOn 4 F (Function.invFunOn F (Icc Vin V0)) (Icc Vin V0) (F '' Icc Vin V0) ∧
    (∀ k : ℕ, 1 ≤ k →
      IsIncrDiffeoOn k f (Function.invFunOn f (Ico u1 0)) (Ico u1 0) (Ico 0 vStar)) ∧
    (0 < vStar ∧ vStar < 2 * rIn ∧
      Ψ '' b0P n u1 Vflat = D ∧
      Ψ '' {p ∈ b0P n u1 Vflat | p.1 = u1} = initialCone rIn ∧
      Ψ '' B0x287.gammaP n u1 = centerLine ∩ D ∧
      Tendsto (fun u => (f u, F (b0VGamma n u))) (𝓝[<] 0) (𝓝 (vStar, vStar)) ∧
      Ψ '' coneC0minus u1 = {p ∈ D | p.2 = vStar} ∧
      (fun V => (vStar, F V)) '' Icc 0 Vflat =
        {p : ℝ × ℝ | p.1 = vStar ∧ p.2 ∈ Icc vStar (2 * rIn)}) ∧
    (ContDiffOn ℝ 3 (gaugeLapse n u1 V0 Ω2 r) D ∧
      ContDiffOn ℝ 4 (gaugeRadius n u1 V0 r) D ∧
      ContDiffOn ℝ 3 (gaugeScalar n u1 V0 r φ) D ∧
      (∀ v ∈ Icc 0 (2 * rIn), gaugeRadius n u1 V0 r (0, v) = v / 2) ∧
      ∀ p ∈ D, 0 ≤ gaugeRadius n u1 V0 r p ∧
        (gaugeRadius n u1 V0 r p = 0 ↔ p ∈ centerLine)) )
    (hCOVGAUGECentreProfile :
      ∀ s ∈ Ico 0 (gaugeF u1 r 0),
        let u := Function.invFunOn (gaugef n u1 r) (Ico u1 0) s
        (∫ σ in s..gaugeF u1 r 0, Real.sqrt (gaugeLapse n u1 V0 Ω2 r (σ, σ))) = -u ∧
        gaugeScalar n u1 V0 r φ (s, s) = -b0c n * Real.log (-u) ∧
        gaugeScalar n u1 V0 r φ (s, s) = -b0c n * Real.log
          (∫ σ in s..gaugeF u1 r 0, Real.sqrt (gaugeLapse n u1 V0 Ω2 r (σ, σ))) ∧
        b0c n ^ 2 = (2 * (n : ℝ) - 1) / (2 * (n : ℝ))) :
    let F := gaugeF u1 r
    let f := gaugef n u1 r
    let Ψ := gaugePsi n u1 r
    let Vin := b0VGamma n u1
    let vStar := F 0
    let rIn := F Vflat / 2
    let D := gaugeD rIn vStar
    (IsIncrDiffeoOn 4 F (Function.invFunOn F (Icc Vin Vflat))
      (Icc Vin Vflat) (Icc 0 (2 * rIn)) ∧
      (∀ k : ℕ, 1 ≤ k → IsIncrDiffeoOn k f
        (Function.invFunOn f (Ico u1 0)) (Ico u1 0) (Ico 0 vStar)) ∧
      (∀ u ∈ Ico u1 0, 1 ≤ derivWithin f (Ico u1 0) u) ∧
      derivWithin f (Ico u1 0) u1 = 1) ∧
    (Ψ '' b0P n u1 Vflat = D ∧
      Ψ '' {p ∈ b0P n u1 Vflat | p.1 = u1} = initialCone rIn ∧
      (∀ v ∈ Icc 0 (2 * rIn), gaugeRadius n u1 V0 r (0, v) = v / 2) ∧
      Ψ '' B0x287.gammaP n u1 = centerLine ∩ D ∧
      Tendsto (fun u => (f u, F (b0VGamma n u))) (𝓝[<] 0) (𝓝 (vStar, vStar)) ∧
      Ψ '' coneC0minus u1 = {p ∈ D | p.2 = vStar} ∧
      (fun V => (vStar, F V)) '' Icc 0 Vflat =
        {p : ℝ × ℝ | p.1 = vStar ∧ p.2 ∈ Icc vStar (2 * rIn)}) ∧
    (ContDiffOn ℝ 3 (gaugeLapse n u1 V0 Ω2 r) D ∧
      ContDiffOn ℝ 4 (gaugeRadius n u1 V0 r) D ∧
      ContDiffOn ℝ 3 (gaugeScalar n u1 V0 r φ) D) ∧
    (∀ s ∈ Ico 0 vStar,
      let u := Function.invFunOn f (Ico u1 0) s
      (∫ σ in s..vStar, Real.sqrt (gaugeLapse n u1 V0 Ω2 r (σ, σ))) = -u ∧
      gaugeScalar n u1 V0 r φ (s, s) = -b0c n * Real.log (-u) ∧
      gaugeScalar n u1 V0 r φ (s, s) = -b0c n * Real.log
        (∫ σ in s..vStar, Real.sqrt (gaugeLapse n u1 V0 Ω2 r (σ, σ))) ∧
      b0c n ^ 2 = (2 * (n : ℝ) - 1) / (2 * (n : ℝ))) := by
  intro F f Ψ Vin vStar rIn D
  obtain ⟨hFd, hfd, hImage, hFields⟩ := hB0GAUGE
  obtain ⟨hFreg, hFder, hFzero, hfreg, hfder, hfnorm, hflim, hfdlim⟩ :=
    hB0GAUGEFfDiffeo
  have hVin : Vin < 0 := b0Vchart_neg hu1.2
  have hVinFlat : Vin < Vflat := hVin.trans hVflat.1
  have hsub : Icc Vin Vflat ⊆ Icc Vin V0 := Icc_subset_Icc_right hVflat.2.le
  have hder : ∀ V ∈ Icc Vin Vflat, 0 < derivWithin F (Icc Vin Vflat) V := by
    intro V hV
    have he := ((hFd.hasDerivWithinAt (by norm_num) (hsub hV)).mono hsub).derivWithin
      (uniqueDiffOn_Icc hVinFlat V hV)
    rw [he]
    exact (hFder V (hsub hV)).2
  have hnt : (Icc Vin Vflat).Nontrivial :=
    ⟨Vin, left_mem_Icc.mpr hVinFlat.le, Vflat, right_mem_Icc.mpr hVinFlat.le, hVinFlat.ne⟩
  have hFsmall := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos
    ordConnected_Icc hnt (hFd.contDiffOn.mono hsub) (by norm_num) hder
  have him : F '' Icc Vin Vflat = Icc 0 (2 * rIn) := by
    have hzero : F Vin = 0 := hFzero
    have htop : F Vflat = 2 * rIn := by dsimp only [rIn]; ring
    apply Subset.antisymm
    · rintro y ⟨V, hV, rfl⟩
      constructor
      · rw [← hzero]
        exact hFd.strictMonoOn.monotoneOn (hsub (left_mem_Icc.mpr hVinFlat.le)) (hsub hV) hV.1
      · rw [← htop]
        exact hFd.strictMonoOn.monotoneOn (hsub hV) (hsub (right_mem_Icc.mpr hVinFlat.le)) hV.2
    · intro y hy
      exact intermediate_value_Icc hVinFlat.le (hFd.contDiffOn.continuousOn.mono hsub)
        (show y ∈ Icc (gaugeF u1 r Vin) (gaugeF u1 r Vflat) by
          change y ∈ Icc (F Vin) (F Vflat)
          rw [hzero, htop]
          exact hy)
  rw [him] at hFsmall
  obtain ⟨hvs, hvr, hP, hCone, hGamma, hb, hC0, hCollapsed⟩ := hImage
  obtain ⟨hΩ, hr, hφ, hRadius, hRC⟩ := hFields
  exact ⟨⟨hFsmall, hfd, hfder, hfnorm⟩,
    ⟨hP, hCone, hRadius, hGamma, hb, hC0, hCollapsed⟩,
    ⟨hΩ, hr, hφ⟩, hCOVGAUGECentreProfile⟩

end CriticalCollapse.CovRootA
