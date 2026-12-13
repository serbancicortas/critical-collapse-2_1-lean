module

public import CriticalCollapse.Proofs.B0x287.Gauge

@[expose] public section

namespace CriticalCollapse.CovRootA

open Set Filter Topology B0 B0x287 DoubleNull

/-- Graph node COV-GAUGE(a): the source
F-f derivative conclusion supplies the concrete increasing diffeomorphisms and
strict endpoint bounds without assuming the assembled B0-GAUGE conclusion. -/
theorem covGaugeDiffeomorphisms_of_inputs {n : ℕ} {uIn V0 Vflat : ℝ}
    {r : ℝ × ℝ → ℝ} (huIn : uIn < 0) (hVflat : Vflat ∈ Ioo 0 V0)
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
    let F := gaugeF uIn r
    let f := gaugef n uIn r
    let Vin := b0VGamma n uIn
    IsIncrDiffeoOn 4 F (Function.invFunOn F (Icc Vin V0))
      (Icc Vin V0) (F '' Icc Vin V0) ∧
    (∀ k : ℕ, 1 ≤ k → IsIncrDiffeoOn k f (Function.invFunOn f (Ico uIn 0))
      (Ico uIn 0) (Ico 0 (F 0))) ∧
    0 < F 0 ∧ F 0 < F Vflat := by
  intro F f Vin
  obtain ⟨hF, hFder, hF0, hf, hfder, _, hflim, _⟩ := hB0GAUGEFfDiffeo
  have hVin : Vin < 0 := b0Vchart_neg huIn
  have hVinV0 : Vin < V0 := hVin.trans (hVflat.1.trans hVflat.2)
  have hnt : (Icc Vin V0).Nontrivial := ⟨Vin, left_mem_Icc.mpr hVinV0.le,
    V0, right_mem_Icc.mpr hVinV0.le, hVinV0.ne⟩
  have hFd := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos
    ordConnected_Icc hnt hF (by norm_num) (fun V hV => (hFder V hV).2)
  have hfd : ∀ k : ℕ, 1 ≤ k →
      IsIncrDiffeoOn k f (Function.invFunOn f (Ico uIn 0)) (Ico uIn 0) (Ico 0 (F 0)) :=
    fun k hk => gauge_halfOpen_diffeo huIn hk (hf k) hfder hF0 hflim
  have hvs : 0 < F 0 := by
    have hh := ((hfd 1 le_rfl).mapsTo ⟨le_rfl, huIn⟩).2
    change F Vin < F 0 at hh
    change F Vin = 0 at hF0
    rwa [hF0] at hh
  have hvr : F 0 < F Vflat := hFd.strictMonoOn
    ⟨hVin.le, (hVflat.1.trans hVflat.2).le⟩ ⟨hVin.le.trans hVflat.1.le, hVflat.2.le⟩ hVflat.1
  exact ⟨hFd, hfd, hvs, hvr⟩


/-- Graph node COV-GAUGE(b): all six coordinate
images follow from the source F-f conclusion. The same concrete radius gauge
maps the cone, centre, ingoing and collapsed boundaries, including endpoints. -/
theorem covGaugeImages_of_inputs {n : ℕ} (hn : 4 ≤ n) {uIn V0 Vflat : ℝ}
    {r : ℝ × ℝ → ℝ} (huIn : uIn < 0) (hVflat : Vflat ∈ Ioo 0 V0)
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
    let F := gaugeF uIn r
      let f := gaugef n uIn r
      let Ψ := gaugePsi n uIn r
      let vStar := F 0
      let rIn := F Vflat / 2
      let D := gaugeD rIn vStar
      Ψ '' b0P n uIn Vflat = D ∧
      Ψ '' {p ∈ b0P n uIn Vflat | p.1 = uIn} = initialCone rIn ∧
      Ψ '' gammaP n uIn = centerLine ∩ D ∧
      Tendsto (fun u => (f u, F (b0VGamma n u))) (𝓝[<] 0) (𝓝 (vStar, vStar)) ∧
      Ψ '' coneC0minus uIn = {p ∈ D | p.2 = vStar} ∧
      (fun V => (vStar, F V)) '' Icc 0 Vflat =
        {p : ℝ × ℝ | p.1 = vStar ∧ p.2 ∈ Icc vStar (2 * rIn)} := by
  intro F f Ψ vStar rIn D
  obtain ⟨hF, hfAll, hvs, hvr⟩ := covGaugeDiffeomorphisms_of_inputs huIn hVflat hB0GAUGEFfDiffeo
  have hf := hfAll 1 le_rfl
  let Vin := b0VGamma n uIn
  let I := Ico uIn 0
  let J := Icc Vin V0
  have hVin : Vin < 0 := b0Vchart_neg huIn
  have hFzero : F Vin = 0 := hB0GAUGEFfDiffeo.2.2.1
  have hfzero : f uIn = 0 := hFzero
  have hflat : Vflat ∈ J := ⟨hVin.le.trans hVflat.1.le, hVflat.2.le⟩
  have hzero : (0 : ℝ) ∈ J := ⟨hVin.le, (hVflat.1.trans hVflat.2).le⟩
  have hΓ : ∀ u ∈ I, b0VGamma n u ∈ J := by
    intro u hu
    exact ⟨(b0Vchart_le_iff (by omega) huIn hu.2).2 hu.1,
      (b0Vchart_neg (n := n) hu.2).le.trans (hVflat.1.trans hVflat.2).le⟩
  have hsmall : F '' Icc Vin Vflat = Icc 0 (F Vflat) := by
    have hab : Vin ≤ Vflat := hVin.le.trans hVflat.1.le
    have hsub : Icc Vin Vflat ⊆ J := Icc_subset_Icc_right hVflat.2.le
    apply Subset.antisymm
    · rintro _ ⟨V,hV,rfl⟩
      have hlo := hF.strictMonoOn.monotoneOn
        (hsub (left_mem_Icc.mpr hab)) (hsub hV) hV.1
      change F Vin ≤ F V at hlo
      rw [hFzero] at hlo
      exact ⟨hlo, hF.strictMonoOn.monotoneOn (hsub hV) hflat hV.2⟩
    · intro y hy
      apply intermediate_value_Icc hab (hF.contDiffOn.continuousOn.mono hsub)
      change y ∈ Icc (F Vin) (F Vflat)
      rwa [hFzero]
  have hP : Ψ '' b0P n uIn Vflat = D := by
    apply Subset.antisymm
    · rintro _ ⟨p,hp,rfl⟩
      have hu : p.1 ∈ I := ⟨hp.1,hp.2.1⟩
      have hV : p.2 ∈ J := ⟨(hΓ p.1 hu).1.trans hp.2.2.1, hp.2.2.2.trans hVflat.2.le⟩
      exact ⟨⟨(hf.mapsTo hu).1,
        hF.strictMonoOn.monotoneOn (hΓ p.1 hu) hV hp.2.2.1,
        by
          change F p.2 ≤ 2 * (F Vflat / 2)
          have hh : F p.2 ≤ F Vflat := hF.strictMonoOn.monotoneOn hV hflat hp.2.2.2
          linarith⟩,
        (hf.mapsTo hu).2⟩
    · intro p hp
      have hu : p.1 ∈ Ico 0 vStar := ⟨hp.1.1,hp.2⟩
      have hv : p.2 ∈ Icc 0 (F Vflat) := ⟨hp.1.1.trans hp.1.2.1, by
        have hh : p.2 ≤ 2 * (F Vflat / 2) := hp.1.2.2
        linarith⟩
      obtain ⟨V,hV,hFV⟩ := hsmall.symm ▸ hv
      let u := Function.invFunOn f I p.1
      have hui : u ∈ I := hf.mapsTo_inv hu
      have hfu : f u = p.1 := hf.rightInvOn hu
      have hVJ : V ∈ J := ⟨hV.1,hV.2.trans hVflat.2.le⟩
      have hΓV : b0VGamma n u ≤ V :=
        (hF.strictMonoOn.le_iff_le (hΓ u hui) hVJ).1 (by
          change f u ≤ F V
          rw [hfu,hFV]; exact hp.1.2.1)
      exact ⟨(u,V),⟨hui.1,hui.2,hΓV,hV.2⟩,Prod.ext hfu hFV⟩
  refine ⟨hP, ?_, ?_, ?_, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨p,⟨hp,he⟩,rfl⟩
      have hpD := hP ▸ mem_image_of_mem Ψ hp
      exact ⟨by change f p.1 = 0; rw [he,hfzero],
        hpD.1.1.trans hpD.1.2.1,hpD.1.2.2⟩
    · intro p hp
      have hv : p.2 ∈ Icc 0 (F Vflat) := ⟨hp.2.1, by
        have hh : p.2 ≤ 2 * (F Vflat / 2) := hp.2.2
        linarith⟩
      obtain ⟨V,hV,hFV⟩ := hsmall.symm ▸ hv
      exact ⟨(uIn,V),⟨⟨le_rfl,huIn,hV.1,hV.2⟩,rfl⟩,
        Prod.ext (by change f uIn = p.1; rw [hfzero,hp.1]) hFV⟩
  · apply Subset.antisymm
    · rintro _ ⟨p,hp,rfl⟩
      have hpP : p ∈ b0P n uIn Vflat := ⟨hp.1,hp.2.1, hp.2.2.ge,
        by rw [hp.2.2]; exact (b0Vchart_neg hp.2.1).le.trans hVflat.1.le⟩
      exact ⟨by change f p.1 = F p.2; rw [hp.2.2]; rfl,
        hP ▸ mem_image_of_mem Ψ hpP⟩
    · intro p hp
      have hu : p.1 ∈ Ico 0 vStar := ⟨hp.2.1.1,hp.2.2⟩
      let u := Function.invFunOn f I p.1
      have hui : u ∈ I := hf.mapsTo_inv hu
      have hfu : f u = p.1 := hf.rightInvOn hu
      exact ⟨(u,b0VGamma n u),⟨hui.1,hui.2,rfl⟩,
        Prod.ext hfu (by change f u = p.2; rw [hfu]; exact hp.1)⟩
  · have hlim : Tendsto f (𝓝[<] 0) (𝓝 vStar) := hB0GAUGEFfDiffeo.2.2.2.2.2.2.1
    exact hlim.prodMk_nhds hlim
  · apply Subset.antisymm
    · rintro _ ⟨p,hp,rfl⟩
      have hpP : p ∈ b0P n uIn Vflat := ⟨hp.1,hp.2.1,
        by rw [hp.2.2]; exact (b0Vchart_neg hp.2.1).le,
        by rw [hp.2.2]; exact hVflat.1.le⟩
      exact ⟨hP ▸ mem_image_of_mem Ψ hpP, by change F p.2 = vStar; rw [hp.2.2]⟩
    · intro p hp
      have hu : p.1 ∈ Ico 0 vStar := ⟨hp.1.1.1,hp.1.2⟩
      let u := Function.invFunOn f I p.1
      have hui : u ∈ I := hf.mapsTo_inv hu
      have hfu : f u = p.1 := hf.rightInvOn hu
      exact ⟨(u,0),⟨hui.1,hui.2,rfl⟩,Prod.ext hfu hp.2.symm⟩
  · have him : F '' Icc 0 Vflat = Icc vStar (F Vflat) := by
      have hsub : Icc 0 Vflat ⊆ J := fun V hV =>
        ⟨hVin.le.trans hV.1,hV.2.trans hVflat.2.le⟩
      apply Subset.antisymm
      · rintro _ ⟨V,hV,rfl⟩
        exact ⟨hF.strictMonoOn.monotoneOn hzero (hsub hV) hV.1,
          hF.strictMonoOn.monotoneOn (hsub hV) hflat hV.2⟩
      · intro y hy
        exact intermediate_value_Icc hVflat.1.le (hF.contDiffOn.continuousOn.mono hsub) hy
    apply Subset.antisymm
    · rintro _ ⟨V,hV,rfl⟩
      have hh : F V ∈ Icc vStar (F Vflat) := him ▸ mem_image_of_mem F hV
      exact ⟨rfl,hh.1,by change F V ≤ 2 * (F Vflat / 2); linarith [hh.2]⟩
    · intro p hp
      have hh : p.2 ∈ Icc vStar (F Vflat) := ⟨hp.2.1,by
        have hh : p.2 ≤ 2 * (F Vflat / 2) := hp.2.2
        linarith⟩
      obtain ⟨V,hV,hFV⟩ := him.symm ▸ hh
      exact ⟨V,hV,Prod.ext hp.1.symm hFV⟩

end CriticalCollapse.CovRootA
