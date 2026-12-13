module

public import CriticalCollapse.Proofs.CovRootA.Chart
public import CriticalCollapse.Proofs.CovRootA.Centre
public import CriticalCollapse.Proofs.B0x287.Gauge

@[expose] public section

namespace CriticalCollapse.CovRootA

open Set Filter Topology B0 B0x287 Elem DoubleNull

/-- Graph node COV-GAUGE#centre-profile, concrete centre
metric identity: centre radius, mass, and normalization imply Omega-bar-squared=J;
the chain rule for f=F composed with V_Gamma gives F'=J f'. Full source predecessor
conclusions are retained rather than adding a centre lapse identity as a premise. -/
theorem centreGaugeIdentities_of_inputs {n : ℕ} (hn : 4 ≤ n) {Λ uIn V0 : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hV0 : 0 < V0)
    (hB0SOL :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2)
    (hB0GAUGEFfDiffeo :
      let F := gaugeF uIn r
      let f := gaugef n uIn r
      let Vin := b0VGamma n uIn
      ContDiffOn ℝ 4 F (Icc Vin V0) ∧
      (∀ V ∈ Icc Vin V0,
        derivWithin F (Icc Vin V0) V = 2 * partialV (b0P n uIn V0) r (uIn, V) ∧
          0 < derivWithin F (Icc Vin V0) V) ∧
      F Vin = 0 ∧
      (∀ k : ℕ, ContDiffOn ℝ k f (Ico uIn 0)) ∧
      (∀ u ∈ Ico uIn 0, 1 ≤ derivWithin f (Ico uIn 0) u) ∧
      derivWithin f (Ico uIn 0) uIn = 1 ∧
      Tendsto f (𝓝[<] 0) (𝓝 (F 0)) ∧
      Tendsto (derivWithin f (Ico uIn 0)) (𝓝[<] 0) atTop) :
    ∀ u ∈ Ico uIn 0,
      let J := 2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)
      Ω2 (u, b0VGamma n u) = J ∧
      derivWithin (gaugeF uIn r) (Icc (b0VGamma n uIn) V0) (b0VGamma n u) =
        derivWithin (gaugef n uIn r) (Ico uIn 0) u * J := by
  intro u hu J
  let I := Ico uIn 0
  let P := b0P n uIn V0
  let Γ := fun w => (w, b0VGamma n w)
  let d := deriv (b0VGamma n) u
  obtain ⟨hJ, hVGd, hJd⟩ := centreChartJacobian hn hu.2
  have hmaps : MapsTo Γ I P := fun w hw =>
    ⟨hw.1, hw.2, le_rfl, (b0Vchart_neg (n := n) hw.2).le.trans hV0.le⟩
  have hr : ContDiffOn ℝ 4 r P := hB0SOL.1.2.2.2.1
  have hD := hB0SOL.1.2.1
  have hp : Γ u ∈ P := hmaps hu
  have hG : HasDerivWithinAt Γ ((1 : ℝ), d) I u :=
    (hasDerivWithinAt_id u I).prodMk hVGd.hasDerivWithinAt
  have hcomp := (hr.differentiableOn (by norm_num) _ hp).hasFDerivWithinAt.comp_hasDerivWithinAt
    u hG hmaps
  have hzero : HasDerivWithinAt (fun w => r (Γ w)) 0 I u :=
    (hasDerivWithinAt_const u I (0 : ℝ)).congr
      (fun w hw => (hB0SOL.2.2 w hw).1) (hB0SOL.2.2 u hu).1
  have hsum := (uniqueDiffOn_Ico uIn 0 u hu).eq_deriv _ hcomp hzero
  have hlin : fderivWithin ℝ r P (Γ u) (1,d) =
      partialU P r (Γ u) + d * partialV P r (Γ u) := by
    rw [show ((1 : ℝ), d) = (1,0) + d • ((0 : ℝ),1) by ext <;> simp]
    simp only [map_add, map_smul, smul_eq_mul, partialU, partialV]
  rw [hlin] at hsum
  have htrace := hB0SOL.2.2 u hu
  have hrv : partialV P r (Γ u) = J / 2 := by
    have hh := (div_eq_iff hJ.ne').mp htrace.2.2.2
    change partialV P r (Γ u) = J / 2
    nlinarith
  have hru : partialU P r (Γ u) = -(1 / 2) := by
    rw [hrv] at hsum
    nlinarith [hJd]
  have hΩne : Ω2 (Γ u) ≠ 0 := (hB0SOL.1.2.2.2.2.2.1 _ hp).ne'
  have hm := htrace.2.1
  change hawkingMass Λ P Ω2 r (Γ u) = 0 at hm
  unfold hawkingMass at hm
  rw [hru, hrv, htrace.1] at hm
  field_simp [hΩne] at hm
  have hΩJ : Ω2 (Γ u) = J := by nlinarith
  refine ⟨hΩJ, ?_⟩
  have hVm : MapsTo (b0VGamma n) I (Icc (b0VGamma n uIn) V0) := by
    intro w hw
    exact ⟨(b0Vchart_le_iff (by omega) (hu.1.trans_lt hu.2) hw.2).2 hw.1,
      (b0Vchart_neg (n := n) hw.2).le.trans hV0.le⟩
  have hFreg := hB0GAUGEFfDiffeo.1
  have hFder := (hFreg.differentiableOn (by norm_num) _ (hVm hu)).hasDerivWithinAt
  have hchain := hFder.comp u hVGd.hasDerivWithinAt hVm
  have hdf : derivWithin (gaugef n uIn r) I u =
      derivWithin (gaugeF uIn r) (Icc (b0VGamma n uIn) V0) (b0VGamma n u) * d :=
    hchain.derivWithin (uniqueDiffOn_Ico uIn 0 u hu)
  rw [hdf, mul_assoc, show d * J = 1 by
    dsimp only [d, J]
    nlinarith [hJd], mul_one]

/-- Graph node COV-GAUGE#centre-profile: the
proper-time and scalar identities for the actual concrete model-gauge fields.
The chart Jacobian and centre lapse normalization are derived from the full B0-SOL
and gauge inputs, and no additional trace or integrability hypothesis is imposed. -/
theorem covGaugeCentreProfile_of_inputs {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 Vflat : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (huIn : uIn < 0) (hV0 : 0 < V0)
    (hB0SOL :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2)
    (hB0GAUGEFfDiffeo :
      let F := gaugeF uIn r
      let f := gaugef n uIn r
      let Vin := b0VGamma n uIn
      ContDiffOn ℝ 4 F (Icc Vin V0) ∧
      (∀ V ∈ Icc Vin V0,
        derivWithin F (Icc Vin V0) V = 2 * partialV (b0P n uIn V0) r (uIn, V) ∧
          0 < derivWithin F (Icc Vin V0) V) ∧
      F Vin = 0 ∧
      (∀ k : ℕ, ContDiffOn ℝ k f (Ico uIn 0)) ∧
      (∀ u ∈ Ico uIn 0, 1 ≤ derivWithin f (Ico uIn 0) u) ∧
      derivWithin f (Ico uIn 0) uIn = 1 ∧
      Tendsto f (𝓝[<] 0) (𝓝 (F 0)) ∧
      Tendsto (derivWithin f (Ico uIn 0)) (𝓝[<] 0) atTop)
    (hB0GAUGE :
    let F := gaugeF uIn r
    let f := gaugef n uIn r
    let Ψ := gaugePsi n uIn r
    let Vin := b0VGamma n uIn
    let vStar := F 0
    let rIn := F Vflat / 2
    let D := gaugeD rIn vStar
    IsIncrDiffeoOn 4 F (Function.invFunOn F (Icc Vin V0)) (Icc Vin V0) (F '' Icc Vin V0) ∧
    (∀ k : ℕ, 1 ≤ k →
      IsIncrDiffeoOn k f (Function.invFunOn f (Ico uIn 0)) (Ico uIn 0) (Ico 0 vStar)) ∧
    (0 < vStar ∧ vStar < 2 * rIn ∧
      Ψ '' b0P n uIn Vflat = D ∧
      Ψ '' {p ∈ b0P n uIn Vflat | p.1 = uIn} = initialCone rIn ∧
      Ψ '' B0x287.gammaP n uIn = centerLine ∩ D ∧
      Tendsto (fun u => (f u, F (b0VGamma n u))) (𝓝[<] 0) (𝓝 (vStar, vStar)) ∧
      Ψ '' coneC0minus uIn = {p ∈ D | p.2 = vStar} ∧
      (fun V => (vStar, F V)) '' Icc 0 Vflat =
        {p : ℝ × ℝ | p.1 = vStar ∧ p.2 ∈ Icc vStar (2 * rIn)}) ∧
    (ContDiffOn ℝ 3 (gaugeLapse n uIn V0 Ω2 r) D ∧
      ContDiffOn ℝ 4 (gaugeRadius n uIn V0 r) D ∧
      ContDiffOn ℝ 3 (gaugeScalar n uIn V0 r φ) D ∧
      (∀ v ∈ Icc 0 (2 * rIn), gaugeRadius n uIn V0 r (0, v) = v / 2) ∧
      ∀ p ∈ D, 0 ≤ gaugeRadius n uIn V0 r p ∧
        (gaugeRadius n uIn V0 r p = 0 ↔ p ∈ centerLine)) ) :
    ∀ s ∈ Ico 0 (gaugeF uIn r 0),
      let u := Function.invFunOn (gaugef n uIn r) (Ico uIn 0) s
      (∫ σ in s..gaugeF uIn r 0, Real.sqrt (gaugeLapse n uIn V0 Ω2 r (σ, σ))) = -u ∧
      gaugeScalar n uIn V0 r φ (s, s) = -b0c n * Real.log (-u) ∧
      gaugeScalar n uIn V0 r φ (s, s) = -b0c n * Real.log
        (∫ σ in s..gaugeF uIn r 0, Real.sqrt (gaugeLapse n uIn V0 Ω2 r (σ, σ))) ∧
      b0c n ^ 2 = (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) := by
  let F := gaugeF uIn r
  let f := gaugef n uIn r
  let fi := Function.invFunOn f (Ico uIn 0)
  let Vin := b0VGamma n uIn
  let b := F 0
  have hf := hB0GAUGE.2.1 2 (by norm_num)
  have hF := hB0GAUGE.1
  have hb : 0 < b := hB0GAUGE.2.2.1.1
  have hfd := hB0GAUGEFfDiffeo.2.2.2.2.1
  have hFi : ∀ s ∈ Ico 0 b,
      Function.invFunOn F (Icc Vin V0) s = b0VGamma n (fi s) := by
    intro s hs
    have hu := hf.mapsTo_inv hs
    have hΓ : b0VGamma n (fi s) ∈ Icc Vin V0 :=
      ⟨(b0Vchart_le_iff (by omega) huIn hu.2).2 hu.1,
        (b0Vchart_neg (n := n) hu.2).le.trans hV0.le⟩
    have hfg : F (b0VGamma n (fi s)) = s := hf.rightInvOn hs
    exact (congrArg (Function.invFunOn F (Icc Vin V0)) hfg).symm.trans (hF.leftInvOn hΓ)
  have htrace : ∀ s ∈ Ico 0 b,
      Real.sqrt (gaugeLapse n uIn V0 Ω2 r (s, s)) = (derivWithin f (Ico uIn 0) (fi s))⁻¹ := by
    intro s hs
    have hu := hf.mapsTo_inv hs
    let J := 2 * (n : ℝ) * |b0VGamma n (fi s)| ^ (2 * (n : ℝ) - 1)
    have hJ : 0 < J := (centreChartJacobian hn hu.2).1
    obtain ⟨hΩJ, hFJ⟩ := centreGaugeIdentities_of_inputs hn hV0 hB0SOL hB0GAUGEFfDiffeo (fi s) hu
    have hdf : 0 < derivWithin f (Ico uIn 0) (fi s) :=
      lt_of_lt_of_le zero_lt_one (hfd _ hu)
    change Real.sqrt (Ω2 (fi s, Function.invFunOn F (Icc Vin V0) s) /
      (derivWithin f (Ico uIn 0) (fi s) *
        derivWithin F (Icc Vin V0) (Function.invFunOn F (Icc Vin V0) s))) = _
    rw [hFi s hs, hΩJ, hFJ]
    have hfrac : J / (derivWithin f (Ico uIn 0) (fi s) *
        (derivWithin f (Ico uIn 0) (fi s) * J)) =
        ((derivWithin f (Ico uIn 0) (fi s))⁻¹) ^ 2 := by
      field_simp [hJ.ne', hdf.ne']
    change Real.sqrt (J / (derivWithin f (Ico uIn 0) (fi s) *
      (derivWithin f (Ico uIn 0) (fi s) * J))) = _
    rw [hfrac, Real.sqrt_sq_eq_abs, abs_of_pos (inv_pos.mpr hdf)]
  intro s hs u
  have hint : (∫ σ in s..b, Real.sqrt (gaugeLapse n uIn V0 Ω2 r (σ, σ))) = -u := by
    rw [intervalIntegral.integral_congr_ae (by
      rw [uIoc_of_le hs.2.le]
      filter_upwards [show ∀ᵐ σ : ℝ ∂MeasureTheory.volume, σ ≠ b from by simp [MeasureTheory.ae_iff]]
        with σ hσb
      intro hσ
      exact htrace σ ⟨hs.1.trans hσ.1.le, lt_of_le_of_ne hσ.2 hσb⟩)]
    exact (centreProperTime huIn hb hf hfd s hs).2
  have hphi : gaugeScalar n uIn V0 r φ (s, s) = -b0c n * Real.log (-u) := by
    change φ (fi s, Function.invFunOn F (Icc Vin V0) s) = _
    rw [hFi s hs]
    exact (hB0SOL.2.2 (fi s) (hf.mapsTo_inv hs)).2.2.1
  exact ⟨hint, hphi, by rw [hint]; exact hphi, b0c_sq_eq n hn⟩

end CriticalCollapse.CovRootA
