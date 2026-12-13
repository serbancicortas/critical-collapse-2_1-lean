module

public import CriticalCollapse.Proofs.FrontierBP.Background
public import CriticalCollapse.Proofs.B0ChainA.Ninth.Complete
public import CriticalCollapse.Proofs.B0ChainA.Ninth.ExteriorComplete
public import CriticalCollapse.Proofs.Prio15.ModelGauge
public import CriticalCollapse.Proofs.BpChainA.MassRates

@[expose] public section
namespace CriticalCollapse.FrontierBP

open Set Filter Topology B0 B0x287 B0ChainB DoubleNull Elem
set_option autoImplicit false

/-- Graph node BP-CONE#m-limit-one: the
coefficient cancellation in paper coordinates gives quadratic mass error,
and the increasing null reparametrization carries its limit to the model cone. -/
theorem bpCone_mLimitOne {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
    {κ C C_I uIn V0 : ℝ} (huIn : uIn < 0) {Ω2 r φ : ℝ × ℝ → ℝ}
    (hbg : IsB0Background n Λ κ C C_I uIn V0 Ω2 r φ)
    {Vflat : ℝ} (hVflat : Vflat ∈ Ioc 0 V0) :
    let rIn := gaugeF uIn r Vflat / 2
    let vStar := gaugeF uIn r 0
    let D₀ := gaugeD rIn vStar
    let P := regionExt uIn V0
    let mPaper := hawkingMass Λ P Ω2 r
    let comparison := fun u : ℝ => 4 * (Ω2 (u, 0))⁻¹ *
      |partialU P r (u, 0)| * partialV P r (u, 0) + |Λ| * r (u, 0)^2
    (∀ u ∈ Ico uIn 0, |mPaper (u, 0) - 1| ≤ comparison u) ∧
    Tendsto comparison (𝓝[<] 0) (𝓝 0) ∧
    Tendsto (fun u => hawkingMass Λ D₀ (gaugeLapse n uIn V0 Ω2 r)
      (gaugeRadius n uIn V0 r) (u, vStar)) (𝓝[<] vStar) (𝓝 1) := by
  intro rIn vStar D₀ P mPaper comparison
  let m := hawkingMass Λ D₀ (gaugeLapse n uIn V0 Ω2 r) (gaugeRadius n uIn V0 r)
  have hV0 : 0 < V0 := hVflat.1.trans_le hVflat.2
  have hsol := hbg.1
  have hext := hbg.2.2.1
  obtain ⟨_, hfSource, hvSource, _, _, _, _, _⟩ :=
    Prio15.gt35_sourceSolution_of_inputs hn hΛ huIn hV0 hsol hext
  let f := gaugef n uIn r
  let fi := Function.invFunOn f (Ico uIn 0)
  have hf : IsIncrDiffeoOn 4 f fi (Ico uIn 0) (Ico 0 vStar) := hfSource
  have hv : 0 < vStar := hvSource
  have hInv := B0x287.gauge_inverse_tendsto huIn hv hf
  have hExtSub : P ⊆ b0P n uIn V0 := fun _ hp =>
    ⟨hp.1, hp.2.1, (b0Vchart_neg hp.2.1).le.trans hp.2.2.1, hp.2.2.2⟩
  have hExtUD : UniqueDiffOn ℝ P := CovRootA.uniqueDiffOn_regionExt hV0
  obtain ⟨_, hC, _, hRates⟩ := hbg.2.2.2.2.2
  have hEstimate (u : ℝ) (hu : u ∈ Ico uIn 0) :
      |mPaper (u, 0) - 1| ≤ comparison u ∧
        comparison u ≤ (4 * C ^ 3 + |Λ| * C ^ 2) * |u| ^ 2 := by
    have hp : (u, (0 : ℝ)) ∈ P := ⟨hu.1, hu.2, le_rfl, hV0.le⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, h8, hdu, _, hlapse, _, _, _, _⟩ := hRates _ hp
    have hr : |r (u, 0)| ≤ C * |u| := by simpa using h8 0 (by norm_num)
    have hdv : |partialV P r (u, 0)| ≤ C * |u| ^ (b0c n ^ 2 + 2) := by
      simpa only [Function.iterate_one, Nat.cast_one, one_mul, add_assoc, one_add_one_eq_two]
        using h8 1 (by norm_num)
    have hvpos : 0 < partialV P r (u, 0) :=
      (hext _ hp).2.trans_le (hext _ hp).1
    have hΩ : 0 < Ω2 (u, 0) := hsol.1.2.2.2.2.2.1 _ (hExtSub hp)
    refine ⟨?_, ?_⟩
    · simpa only [comparison, mPaper, abs_of_neg hΛ, abs_of_pos hvpos] using
        BpChainA.mass_error_bound (D := P) (r := r) hΛ.le hΩ
    · have huAbs : 0 < |u| := abs_pos.mpr hu.2.ne
      have hPower := Real.rpow_pos_of_pos huAbs (b0c n ^ 2)
      have hInvBound := one_div_le_one_div_of_le (mul_pos (inv_pos.mpr hC) hPower) hlapse
      simp only [one_div, mul_inv_rev, inv_inv] at hInvBound
      have hdvBound : partialV P r (u, 0) ≤ C * (|u| ^ (b0c n ^ 2) * |u| ^ 2) := by
        simpa only [Real.rpow_add huAbs, Real.rpow_two, abs_of_pos hvpos] using hdv
      have hrSq : r (u, 0) ^ 2 ≤ C ^ 2 * |u| ^ 2 := by
        simpa only [← sq, sq_abs, mul_pow] using mul_self_le_mul_self (abs_nonneg _) hr
      dsimp only [comparison]
      calc
        _ ≤ 4 * ((|u| ^ (b0c n ^ 2))⁻¹ * C) * C *
              (C * (|u| ^ (b0c n ^ 2) * |u| ^ 2)) + |Λ| * (C ^ 2 * |u| ^ 2) := by
              gcongr
        _ = _ := by field_simp
  have hComparison : Tendsto comparison (𝓝[<] 0) (𝓝 0) := by
    apply squeeze_zero' (g := fun u : ℝ => (4 * C ^ 3 + |Λ| * C ^ 2) * |u| ^ 2)
    · filter_upwards [Ioo_mem_nhdsLT huIn] with u hu
      exact (abs_nonneg _).trans (hEstimate u ⟨hu.1.le, hu.2⟩).1
    · filter_upwards [Ioo_mem_nhdsLT huIn] with u hu
      exact (hEstimate u ⟨hu.1.le, hu.2⟩).2
    · have hc : ContinuousAt (fun u : ℝ => (4 * C ^ 3 + |Λ| * C ^ 2) * |u| ^ 2) 0 := by
        fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hPaper : Tendsto (fun u => mPaper (u, 0)) (𝓝[<] 0) (𝓝 1) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq]
    apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => abs_nonneg _)) _ hComparison
    filter_upwards [Ioo_mem_nhdsLT huIn] with u hu
    exact (hEstimate u ⟨hu.1.le, hu.2⟩).1
  have hFF := b0GaugeFf_fromSolution_of_inputs hn hΛ huIn hsol hext hV0
  obtain ⟨hReparam, hr, hφ, hΩ⟩ := gaugeReparam_of_inputs huIn hVflat hFF hn
  have hFlatSub : b0P n uIn Vflat ⊆ b0P n uIn V0 := fun _ hp =>
    ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans hVflat.2⟩
  have hFlatUD := CovRootA.uniqueDiffOn_b0P hn (uIn := uIn) hVflat.1
  have hFlatSol := Model2.isDoubleNullSolution_mono hsol.1 hFlatSub hFlatUD
  have hEq (u : ℝ) (hu : u ∈ Ico uIn 0) :
      m (f u, vStar) =
        mPaper (u, 0) := by
    have hp : (u, (0 : ℝ)) ∈ b0P n uIn Vflat :=
      ⟨hu.1, hu.2, (b0Vchart_neg hu.2).le, hVflat.1.le⟩
    have he : (u, (0 : ℝ)) ∈ P := ⟨hu.1, hu.2, le_rfl, hV0.le⟩
    have hd := hsol.1.2.2.2.1.differentiableOn (by norm_num) (u, 0) (hFlatSub hp)
    have hUF := Model2.partialU_subset hFlatSub hFlatUD hp hd
    have hVF := Model2.partialV_subset hFlatSub hFlatUD hp hd
    have hUE := Model2.partialU_subset hExtSub hExtUD he hd
    have hVE := Model2.partialV_subset hExtSub hExtUD he hd
    have hm := (hawkingMass_sign_reparam hReparam hr hφ hΩ hFlatSol hp).1
    change m (f u, vStar) = _ at hm
    exact hm.trans (by simp only [mPaper, hawkingMass, hUF, hVF, hUE, hVE])
  refine ⟨fun u hu => (hEstimate u hu).1, hComparison, ?_⟩
  change Tendsto (fun u => m (u, vStar)) (𝓝[<] vStar) (𝓝 1)
  apply (hPaper.comp hInv).congr'
  filter_upwards [Ioo_mem_nhdsLT hv] with u hu
  have hu' : u ∈ Ico 0 vStar := ⟨hu.1.le, hu.2⟩
  have he := hEq _ (hf.mapsTo_inv hu')
  rw [hf.rightInvOn hu'] at he
  exact he.symm

end CriticalCollapse.FrontierBP
