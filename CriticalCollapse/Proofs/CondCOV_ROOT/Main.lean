module

public import CriticalCollapse.Proofs.Skel.COV_ROOT
public import CriticalCollapse.Proofs.Skel.COV_GAUGE
public import CriticalCollapse.Proofs.Skel.COV_ROOT_centre_profile
public import CriticalCollapse.Proofs.B0Univ.Wiring
public import CriticalCollapse.Proofs.B0ChainC.PositiveComplete
public import CriticalCollapse.Proofs.FrontierCut.BackgroundLimit
public import CriticalCollapse.Proofs.FrontierW81.Existence
public import CriticalCollapse.Proofs.P66ExtA.LiveComparisonCutoff
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology B0 B0x287 B0ChainB Bpx292 DoubleNull Elem FrontierBP Geom GtMisc

set_option autoImplicit false

/-- The covering IVT on a fixed background at any positive interior cutoff.
This form allows the coefficient in the root's cutoff to be the one supplied
in its statement. -/
private theorem covering_at_fixed_cutoff
    {n : ℕ} {Λ κ CE CI uIn₀ V₀ VFlat : ℝ} {Ωbg rbg φbg : ℝ × ℝ → ℝ}
    (huIn₀ : uIn₀ < 0) (hVFlat : VFlat ∈ Ioo 0 V₀)
    (hBg : IsB0Background n Λ κ CE CI uIn₀ V₀ Ωbg rbg φbg)
    {rIn : ℝ} (hrIn : rIn ∈ Ioo 0 (rbg (uIn₀, VFlat))) :
    ∃ u₁ ∈ Ioo uIn₀ 0, rbg (u₁, VFlat) = rIn := by
  have hCont := (B0ChainC.covBgCont_of_inputs hVFlat hBg.1).continuousOn
  have ⟨_, _, _, hPos, _, _, _, _, hExterior⟩ := hBg
  have hCollapse := (FrontierCut.covBgLim n huIn₀ hVFlat rbg
    (fun p hp => ⟨(hPos.2 p hp).1, (hPos.2 p hp).2.1⟩)
    (fun p hp => (hExterior p hp).2.2.2.2.2.2.1)).2
  have hNear : ∀ᶠ u in 𝓝[<] (0 : ℝ), u ∈ Ioo uIn₀ 0 := Ioo_mem_nhdsLT huIn₀
  obtain ⟨u', hu', hru'⟩ :=
    (hNear.and (hCollapse.eventually (eventually_lt_nhds hrIn.1))).exists
  obtain ⟨u₁, hu₁, hr₁⟩ := intermediate_value_Icc' hu'.1.le
    (hCont.mono (fun _ hx => ⟨hx.1, hx.2.trans_lt hu'.2⟩))
    (show rIn ∈ Icc (rbg (u', VFlat)) (rbg (uIn₀, VFlat)) from ⟨hru'.le, hrIn.2.le⟩)
  refine ⟨u₁, ⟨lt_of_le_of_ne hu₁.1 ?_, hu₁.2.trans_lt hu'.2⟩, hr₁⟩
  intro he
  subst u₁
  exact hrIn.2.ne hr₁.symm

/-- The mass limit on the original exterior transfers to the model gauge
at the cone selected by the covering argument. -/
private theorem mass_at_selected_cone
    {n : ℕ} (hn : 4 ≤ n) {Λ κ CE CI uIn₀ u₁ V₀ VFlat : ℝ}
    (hΛ : Λ < 0) (hu₁ : u₁ ∈ Ico uIn₀ 0) (hVFlat : VFlat ∈ Ioc 0 V₀)
    {Ωbg rbg φbg : ℝ × ℝ → ℝ}
    (hBg : IsB0Background n Λ κ CE CI uIn₀ V₀ Ωbg rbg φbg) :
    let vStar := gaugeF u₁ rbg 0
    let D := gaugeD (gaugeF u₁ rbg VFlat / 2) vStar
    Tendsto (fun s => hawkingMass Λ D (gaugeLapse n u₁ V₀ Ωbg rbg)
      (gaugeRadius n u₁ V₀ rbg) (s, vStar)) (𝓝[<] vStar) (𝓝 1) := by
  intro vStar D
  have hV₀ := hVFlat.1.trans_le hVFlat.2
  have hExtIn : regionExt uIn₀ V₀ ⊆ b0P n uIn₀ V₀ := fun _ hp =>
    ⟨hp.1, hp.2.1, (b0Vchart_neg hp.2.1).le.trans hp.2.2.1, hp.2.2.2⟩
  have hExtDiff := CovRootA.uniqueDiffOn_regionExt (uIn := uIn₀) hV₀
  have hExtSol := Model2.isDoubleNullSolution_mono hBg.1.1 hExtIn hExtDiff
  have ⟨_, _, _, _, _, _, hCE, _, hExterior⟩ := hBg
  have hRect : regionExt uIn₀ V₀ = Ico uIn₀ 0 ×ˢ Icc 0 V₀ := by
    ext p
    simp only [regionExt, mem_ofPred_eq, mem_prod, mem_Ico, mem_Icc, and_assoc]
  rw [hRect] at hExtSol hExterior
  have hMass := (BpChainA.mass_limit_paper_of_inputs
    (c := b0c n) (α := b0alpha n) (κ := κ) hΛ.le (hu₁.1.trans_lt hu₁.2) hV₀.le hCE
    ⟨hExtSol, fun _ _ => ⟨rfl, rfl, rfl⟩, by simpa only [sub_neg_eq_add, neg_div] using
      hExterior⟩).2
  have hSol := CovRootA.covRestrictDerived_sol_of_inputs hn hu₁ hV₀ hBg.1
  have hExt := B0Univ.b0Extpos_restrict hV₀ hBg.1 hBg.2.2.1 hu₁
  have hFF := b0GaugeFf_fromSolution_of_inputs hn hΛ hu₁.2 hSol hExt hV₀
  obtain ⟨hChart, hRadius, hScalar, hLapse⟩ := gaugeReparam_of_inputs hu₁.2 hVFlat hFF hn
  have hFlatIn : b0P n u₁ VFlat ⊆ b0P n uIn₀ V₀ :=
    fun _ hp => ⟨hu₁.1.trans hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans hVFlat.2⟩
  have hFlatDiff := CovRootA.uniqueDiffOn_b0P hn (uIn := u₁) hVFlat.1
  have hFlatSol := Model2.isDoubleNullSolution_mono hBg.1.1 hFlatIn hFlatDiff
  have hg := b0Gauge_fromSolution_of_inputs hn hΛ hu₁.2 hVFlat hSol hExt
  have hf := hg.2.1.1 4 (by norm_num)
  rw [← hRect] at hMass
  apply (hMass.comp (gauge_inverse_tendsto hu₁.2 hg.2.2.1.1 hf)).congr'
  filter_upwards [Ioo_mem_nhdsLT hg.2.2.1.1] with s hs
  have hs' : s ∈ Ico 0 vStar := ⟨hs.1.le, hs.2⟩
  let t := Function.invFunOn (gaugef n u₁ rbg) (Ico u₁ 0) s
  have ht : t ∈ Ico u₁ 0 := hf.mapsTo_inv hs'
  have hp : (t, (0 : ℝ)) ∈ b0P n u₁ VFlat :=
    ⟨ht.1, ht.2, (b0Vchart_neg ht.2).le, hVFlat.1.le⟩
  have he : (t, (0 : ℝ)) ∈ regionExt uIn₀ V₀ :=
    ⟨hu₁.1.trans ht.1, ht.2, le_rfl, hV₀.le⟩
  have hd := hBg.1.1.2.2.2.1.differentiableOn (by norm_num) _ (hFlatIn hp)
  have hc := (hawkingMass_sign_reparam hChart hRadius hScalar hLapse hFlatSol hp).1
  change hawkingMass Λ D (gaugeLapse n u₁ V₀ Ωbg rbg) (gaugeRadius n u₁ V₀ rbg)
      (gaugef n u₁ rbg t, vStar) = _ at hc
  rw [show gaugef n u₁ rbg t = s from hf.rightInvOn hs'] at hc
  change hawkingMass Λ (regionExt uIn₀ V₀) Ωbg rbg (t, 0) =
    hawkingMass Λ D (gaugeLapse n u₁ V₀ Ωbg rbg) (gaugeRadius n u₁ V₀ rbg) (s, vStar)
  rw [hc]
  simp only [hawkingMass, Model2.partialU_subset hFlatIn hFlatDiff hp hd,
    Model2.partialV_subset hFlatIn hFlatDiff hp hd, Model2.partialU_subset hExtIn hExtDiff he hd,
    Model2.partialV_subset hExtIn hExtDiff he hd]

/-- Cover every radius in the root's interval on the given background.
The positive branch has the required regularity, trapped circles and
spacelike-only singularities.
The zero datum satisfies local nakedness and the centre profile. -/
theorem COV_ROOT_covered_nonnegative
    (h_COV_GAUGE : Skel.COV_GAUGE)
    (h_COV_ROOT_centre_profile : Skel.COV_ROOT_centre_profile)
    (Λ : ℝ) (hΛ : Λ < 0) (n : ℕ) (hn : 4 ≤ n)
    (κ CE CI : ℝ) (uIn₀ : ℝ) (huIn₀ : uIn₀ ∈ Ioo (-1 : ℝ) 0)
    (V₀ : ℝ) (hV₀ : 0 < V₀) (Ωbg rbg φbg : ℝ × ℝ → ℝ)
    (hBg : IsB0Background n Λ κ CE CI uIn₀ V₀ Ωbg rbg φbg) :
    let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(b0c n ^ 2 + 2))
    let VFlat := min (κ₁ * V₀ / 2) V₀ / 2
    ∃ r₀ > 0, r₀ = rbg (uIn₀, VFlat) ∧
      ∀ rIn ∈ Ioo 0 r₀, ∃ u₁ ∈ Ioo uIn₀ 0, rbg (u₁, VFlat) = rIn ∧
        let vStar := gaugeF u₁ rbg 0
        let φ₀ := initialScalar n u₁ V₀ rbg φbg
        0 < vStar ∧ vStar < 2 * rIn ∧
        (∀ ε > 0,
          (∀ lam ∈ Ico 0 ε, ContDiffOn ℝ 3 (Bpx292.phiLam φ₀ vStar lam) (Icc 0 rIn)) ∧
          (∃ M, ∀ lam ∈ Ico 0 ε, YClass.ckNorm 3 rIn (Bpx292.phiLam φ₀ vStar lam) ≤ M) ∧
          ∀ j ≤ 2, ∀ lam₀ ∈ Ico 0 ε,
            TendstoUniformlyOn
              (fun lam => iteratedDerivWithin j (Bpx292.phiLam φ₀ vStar lam) (Icc 0 rIn))
              (iteratedDerivWithin j (Bpx292.phiLam φ₀ vStar lam₀) (Icc 0 rIn))
              (𝓝[Ico 0 ε] lam₀) (Icc 0 rIn)) ∧
        (∀ lam : ℝ, ∃ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (Bpx292.phiLam φ₀ vStar lam) D Ω2 r ψ) ∧
        (∀ lam : ℝ, 0 < lam → ∀ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (Bpx292.phiLam φ₀ vStar lam) D Ω2 r ψ →
          HasTrappedCircle D r ∧ HasSpacelikeOnlySingularity rIn D r) ∧
        (∀ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn φ₀ D Ω2 r ψ →
          IsLocallyNaked rIn D r) ∧
        (∀ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn φ₀ D Ω2 r ψ →
          ∃ b ∈ centerEndpoint D, ∀ s : ℝ, (s, s) ∈ D →
            ψ (s, s) = -Real.sqrt ((2 * n - 1) / (2 * n)) *
              Real.log (∫ σ in s..b.1, Real.sqrt (Ω2 (σ, σ)))) := by
  intro κ₁ VFlat
  have hκ : 0 < κ := by
    have hp := (hBg.2.2.1 (uIn₀, 0) ⟨le_rfl, huIn₀.2, le_rfl, hV₀.le⟩).2
    have h := pos_of_mul_pos_left hp (by positivity)
    linarith
  have ⟨_, _, _, _, _, _, hCE, _, _⟩ := hBg
  obtain ⟨_, sharp, flat, _, _, _, _, hWidth, hSharp, _, hFlat, hFlatMem, _, _, _⟩ :=
    P66ExtA.exteriorLiveCutoff_backgroundData (n := n) huIn₀.2 hV₀ hκ hCE
      (fun p hp => ((hBg.2.2.2.1.2 p hp).2.1).trans (hBg.2.2.2.1.2 p hp).1)
  have hVFlat : VFlat ∈ Ioo 0 V₀ := by
    rw [hFlat, hSharp, hWidth] at hFlatMem
    exact hFlatMem
  refine ⟨rbg (uIn₀, VFlat), B0ChainC.covR0_fromRpos_of_inputs huIn₀.2 hVFlat
    hBg.2.2.2.1, rfl, ?_⟩
  intro rIn hrIn
  obtain ⟨u₁, hu₁, rfl⟩ := covering_at_fixed_cutoff huIn₀.2 hVFlat hBg hrIn
  refine ⟨u₁, hu₁, rfl, ?_⟩
  intro vStar φ₀
  have hu : u₁ ∈ Ico uIn₀ 0 := ⟨hu₁.1.le, hu₁.2⟩
  have hVFlat' : VFlat ∈ Ioc 0 V₀ := ⟨hVFlat.1, hVFlat.2.le⟩
  have hGauge := h_COV_GAUGE hn hΛ hBg hVFlat hu
  have hF (V : ℝ) : gaugeF u₁ rbg V / 2 = rbg (u₁, V) := by unfold gaugeF; ring
  have hvStar : 0 < vStar := by
    have hs := (hGauge.1.2.1 1 le_rfl).mapsTo
      (show u₁ ∈ Ico u₁ 0 from ⟨le_rfl, hu₁.2⟩)
    exact hs.1.trans_lt hs.2
  have hvStarCut : vStar < 2 * rbg (u₁, VFlat) := by
    have hCentre := (b0Vchart_neg (n := n) hu₁.2).le
    have hlt := hGauge.1.1.strictMonoOn ⟨hCentre, hVFlat.1.le⟩
      ⟨hCentre.trans hVFlat.1.le, le_rfl⟩ hVFlat.1
    change gaugeF u₁ rbg 0 < _
    linarith only [hlt, hF VFlat]
  have hSol := CovRootA.covRestrictDerived_sol_of_inputs hn hu hV₀ hBg.1
  have hExt := B0Univ.b0Extpos_restrict hV₀ hBg.1 hBg.2.2.1 hu
  have hMain := B0ChainC.b0Main_allCutoffs_of_inputs hn hΛ hu₁.2 hSol hExt VFlat hVFlat'
  refine ⟨hvStar, hvStarCut, ?_, ?_, ?_, ?_, ?_⟩
  · intro ε hε
    have hDatum : ContDiffOn ℝ 3 φ₀ (Icc 0 (rbg (u₁, VFlat))) := by
      simpa only [hF] using hMain.1.2
    obtain ⟨hMembers, hBound, _⟩ := Bpx292.bpReg_of_inputs hvStar hvStarCut hε hDatum
    exact ⟨hMembers, ⟨_, hBound⟩, fun j hj lam₀ _ =>
      Bpx292.bpReg_continuity_of_inputs hvStar hvStarCut hDatum hj lam₀⟩
  · intro lam
    obtain ⟨D, Ω2, r, ψ, hMax, _⟩ :=
      (FrontierW81.bpExistLam hn hΛ hu₁.2 hSol hExt hVFlat' lam).2
    exact ⟨D, Ω2, r, ψ, by simpa only [hF] using hMax⟩
  · intro lam hlam D Ω2 r ψ hMax
    let R := gaugeF u₁ rbg VFlat / 2
    let D₀ := gaugeD R vStar
    let Ωm := gaugeLapse n u₁ V₀ Ωbg rbg
    let rm := gaugeRadius n u₁ V₀ rbg
    let ψm := gaugeScalar n u₁ V₀ rbg φbg
    have hR : R = rbg (u₁, VFlat) := hF VFlat
    have hBlowup := (b0Blowup_fromSolution_of_inputs hn hΛ hu₁.2 hSol hExt hV₀).2
    have hMass := mass_at_selected_cone hn hΛ hu hVFlat' hBg
    have hCut : vStar ∈ Ioo 0 (2 * R) := ⟨hvStar, by rwa [hR]⟩
    have hInst := BpChainC.General.bpInst_closed (by norm_num : 2 ≤ (5 : ℕ))
      hΛ hCut hMain.2.1 rfl hMain.2.2.2.1.2.1 hBlowup hMass
    have hRoot := BpChainC.bpRoot_of_inputs Λ hΛ R vStar hCut φ₀ hMain.1.2
      D₀ Ωm rm ψm rfl hMain.2.1 hMain.2.2.2.1.2.1 hBlowup hMass (by
        intro μ hμ D' Ω' r' ψ' hMax'
        simpa only [BpChainC.General.sourceVSharp, BpChainC.General.curveHeight,
          Bpx292.sourceVSharp, Nat.cast_ofNat, show (10 : ℝ) * 5 = 50 by norm_num]
          using hInst μ hμ (D := D') (Ω2 := Ω') (r := r') (φ := ψ') hMax')
    have hMax' : IsMaximalDevelopment 3 Λ R (Bpx292.phiLam φ₀ vStar lam) D Ω2 r ψ := by
      rwa [hR]
    have hPos := (hRoot lam hlam).2 D Ω2 r ψ hMax'
    have hOuter := B0ChainC.firstSingularCentre_lt_outer_of_singularBoundary hMax'.1.2.1
      hPos.2.2.2.2.1 hPos.2.2.2.2.2.2
    exact ⟨hPos.1, by
      rw [← hR]
      exact (spbPred_geometric_of_inputs hMax' hΛ hPos.2.2.2.1 hOuter hPos.2.2.2.2.2.1).1⟩
  · exact B0Univ.covRoot_locallyNaked_on_any_background hn hBg.1 hΛ hV₀ hBg.2.2.1
      hu (fun V => rbg (u₁, V)) φ₀ (fun _ _ => rfl) (fun _ _ => rfl) hVFlat'
  · simpa only [hF] using h_COV_ROOT_centre_profile hn hΛ hBg hVFlat hu

end CriticalCollapse.Cond
