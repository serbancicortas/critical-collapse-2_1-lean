module

public import CriticalCollapse.Proofs.B0x287.Gauge
public import CriticalCollapse.Proofs.B0x287.Radius

@[expose] public section

namespace CriticalCollapse.B0ChainB

open Set Filter Topology B0 B0x287 DoubleNull

section Gauge

variable {n : ℕ} {uIn V0 Vflat : ℝ} {r : ℝ × ℝ → ℝ}
variable (huIn : uIn < 0) (hVflat : Vflat ∈ Ioc 0 V0)
variable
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

include huIn hVflat hB0GAUGEFfDiffeo

/-- Graph node B0-GAUGE#F-f-diffeo, inverse
construction from its full direct conclusion. Both inverse maps and the strict
endpoint bounds are consequences, with no extra derivative premise. -/
theorem gaugeDiffeos_of_inputs :
    let F := gaugeF uIn r
    let f := gaugef n uIn r
    let Vin := b0VGamma n uIn
    let vStar := F 0
    let rIn := F Vflat / 2
    IsIncrDiffeoOn 4 F (Function.invFunOn F (Icc Vin V0)) (Icc Vin V0) (F '' Icc Vin V0) ∧
    (∀ k : ℕ, 1 ≤ k →
      IsIncrDiffeoOn k f (Function.invFunOn f (Ico uIn 0)) (Ico uIn 0) (Ico 0 vStar)) ∧
    0 < vStar ∧ vStar < 2 * rIn := by
  intro F f Vin vStar rIn
  obtain ⟨hF, hFder, hF0, hf, hfder, _, hflim, _⟩ := hB0GAUGEFfDiffeo
  have hVin : Vin < 0 := b0Vchart_neg huIn
  have hVinV0 : Vin < V0 := hVin.trans (hVflat.1.trans_le hVflat.2)
  have hnt : (Icc Vin V0).Nontrivial := ⟨Vin, left_mem_Icc.mpr hVinV0.le,
    V0, right_mem_Icc.mpr hVinV0.le, hVinV0.ne⟩
  have hFd := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos
    ordConnected_Icc hnt hF (by norm_num) (fun V hV => (hFder V hV).2)
  have hf0 : f uIn = 0 := hF0
  have hfd : ∀ k : ℕ, 1 ≤ k →
      IsIncrDiffeoOn k f (Function.invFunOn f (Ico uIn 0)) (Ico uIn 0) (Ico 0 vStar) :=
    fun k hk => gauge_halfOpen_diffeo huIn hk (hf k) hfder hf0 hflim
  have huMid : uIn / 2 ∈ Ico uIn 0 := ⟨by linarith, by linarith⟩
  have hvs : 0 < vStar := by
    have h1 := (hfd 1 le_rfl).strictMonoOn ⟨le_rfl, huIn⟩ huMid (by linarith)
    have h2 := (hfd 1 le_rfl).mapsTo huMid
    rw [hf0] at h1
    exact h1.trans h2.2
  have hvr : vStar < 2 * rIn := by
    have h0 : (0 : ℝ) ∈ Icc Vin V0 := ⟨hVin.le, hVflat.1.le.trans hVflat.2⟩
    have hflat : Vflat ∈ Icc Vin V0 := ⟨hVin.le.trans hVflat.1.le, hVflat.2⟩
    have h := hFd.strictMonoOn h0 hflat hVflat.1
    change F 0 < 2 * (F Vflat / 2)
    linarith
  exact ⟨hFd, hfd, hvs, hvr⟩

/-- Graph node B0-GAUGE#Psi-image: all six
image and limit clauses, for the actual source maps. The limit endpoint `F 0`
is defined before the independent cutoff `Vflat`. -/
theorem b0GaugePsiImage_of_inputs (hn : 1 ≤ n) :
    let F := gaugeF uIn r
    let f := gaugef n uIn r
    let Ψ := gaugePsi n uIn r
    let vStar := F 0
    let rIn := F Vflat / 2
    let D := gaugeD rIn vStar
    Ψ '' b0P n uIn Vflat = D ∧
    Ψ '' {p ∈ b0P n uIn Vflat | p.1 = uIn} = initialCone rIn ∧
    Ψ '' gammaP n uIn = centerLine ∩ D ∧
    Tendsto (fun u => (f u, F (b0VGamma n u))) (𝓝[<] 0) (𝓝 (vStar,vStar)) ∧
    Ψ '' coneC0minus uIn = {p ∈ D | p.2 = vStar} ∧
    (fun V => (vStar,F V)) '' Icc 0 Vflat =
      {p : ℝ × ℝ | p.1 = vStar ∧ p.2 ∈ Icc vStar (2 * rIn)} := by
  intro F f Ψ vStar rIn D
  obtain ⟨hF, hfAll, hvs, hvr⟩ := gaugeDiffeos_of_inputs huIn hVflat hB0GAUGEFfDiffeo
  change IsIncrDiffeoOn 4 F (Function.invFunOn F (Icc (b0VGamma n uIn) V0))
    (Icc (b0VGamma n uIn) V0) (F '' Icc (b0VGamma n uIn) V0) at hF
  have hf := hfAll 1 le_rfl
  have hf0 : f uIn = 0 := hB0GAUGEFfDiffeo.2.2.1
  have hF0 : F (b0VGamma n uIn) = 0 := hB0GAUGEFfDiffeo.2.2.1
  have hΓ : ∀ u ∈ Ico uIn 0, b0VGamma n u ∈ Icc (b0VGamma n uIn) V0 := by
    intro u hu
    exact ⟨(b0Vchart_le_iff hn huIn hu.2).2 hu.1,
      (b0Vchart_neg (n := n) hu.2).le.trans (hVflat.1.le.trans hVflat.2)⟩
  have hflat : Vflat ∈ Icc (b0VGamma n uIn) V0 :=
    ⟨(b0Vchart_neg (n := n) huIn).le.trans hVflat.1.le,hVflat.2⟩
  have hzero : (0 : ℝ) ∈ Icc (b0VGamma n uIn) V0 :=
    ⟨(b0Vchart_neg (n := n) huIn).le,hVflat.1.le.trans hVflat.2⟩
  have hcoord : ∀ p ∈ b0P n uIn Vflat,
      p.1 ∈ Ico uIn 0 ∧ p.2 ∈ Icc (b0VGamma n uIn) V0 := by
    intro p hp
    exact ⟨⟨hp.1,hp.2.1⟩, (hΓ _ ⟨hp.1,hp.2.1⟩).1.trans hp.2.2.1,
      hp.2.2.2.trans hVflat.2⟩
  have hmap : ∀ p ∈ b0P n uIn Vflat, Ψ p ∈ D := by
    intro p hp
    have hc := hcoord p hp
    have hfu := hf.mapsTo hc.1
    have huv : f p.1 ≤ F p.2 := hF.strictMonoOn.monotoneOn (hΓ _ hc.1) hc.2 hp.2.2.1
    have hvtop : F p.2 ≤ F Vflat := hF.strictMonoOn.monotoneOn hc.2 hflat hp.2.2.2
    refine ⟨⟨hfu.1,huv,?_⟩,hfu.2⟩
    change F p.2 ≤ 2 * rIn
    dsimp only [rIn]
    linarith
  have hinv : ∀ p ∈ D, ∃ q ∈ b0P n uIn Vflat, Ψ q = p := by
    intro p hp
    have huJ : p.1 ∈ Ico 0 vStar := ⟨hp.1.1,hp.2⟩
    have hu := hf.mapsTo_inv huJ
    have hpV : p.2 ∈ F '' Icc (b0VGamma n uIn) V0 := by
      have hlow : F (b0VGamma n uIn) ≤ p.2 := by rw [hF0]; exact hp.1.1.trans hp.1.2.1
      have htop : p.2 ≤ F Vflat := by have := hp.1.2.2; dsimp [rIn] at this; linarith
      exact hF.ordConnected'.out (mem_image_of_mem F (left_mem_Icc.mpr (hzero.1.trans hzero.2)))
        (mem_image_of_mem F hflat) ⟨hlow,htop⟩
    let V := Function.invFunOn F (Icc (b0VGamma n uIn) V0) p.2
    have hV := hF.mapsTo_inv hpV
    have hFV : F V = p.2 := hF.rightInvOn hpV
    have hfiu : f (Function.invFunOn f (Ico uIn 0) p.1) = p.1 := hf.rightInvOn huJ
    have hVΓ : b0VGamma n (Function.invFunOn f (Ico uIn 0) p.1) ≤ V := by
      apply hF.strictMonoOn.le_iff_le (hΓ _ hu) hV |>.mp
      change f (Function.invFunOn f (Ico uIn 0) p.1) ≤ F V
      rw [hfiu,hFV]
      exact hp.1.2.1
    have hVflat : V ≤ Vflat := by
      apply (hF.strictMonoOn.le_iff_le hV hflat).mp
      rw [hFV]
      have := hp.1.2.2
      dsimp [rIn] at this
      linarith
    exact ⟨(_,V),⟨hu.1,hu.2,hVΓ,hVflat⟩,Prod.ext hfiu hFV⟩
  have himage : Ψ '' b0P n uIn Vflat = D := by
    exact Subset.antisymm (by rintro _ ⟨q,hq,rfl⟩; exact hmap q hq) (fun p hp => hinv p hp)
  refine ⟨himage, ?_, ?_, ?_, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨q,⟨hq,hqu⟩,rfl⟩
      have hD := hmap q hq
      exact ⟨by change f q.1 = 0; rw [hqu,hf0], hD.1.1.trans hD.1.2.1,hD.1.2.2⟩
    · intro p hp
      have hpD : p ∈ D := ⟨⟨by rw [hp.1],by rw [hp.1]; exact hp.2.1,hp.2.2⟩,by change p.1 < vStar; rw [hp.1]; exact hvs⟩
      obtain ⟨q,hq,hqp⟩ := hinv p hpD
      refine ⟨q,⟨hq,?_⟩,hqp⟩
      apply hf.strictMonoOn.injOn (hcoord q hq).1 ⟨le_rfl,huIn⟩
      exact (congrArg Prod.fst hqp).trans (hp.1.trans hf0.symm)
  · apply Subset.antisymm
    · rintro _ ⟨q,hq,rfl⟩
      have hqP : q ∈ b0P n uIn Vflat :=
        ⟨hq.1,hq.2.1,hq.2.2.ge,by rw [hq.2.2]; exact (b0Vchart_neg hq.2.1).le.trans hVflat.1.le⟩
      exact ⟨by change f q.1 = F q.2; rw [hq.2.2]; rfl,hmap q hqP⟩
    · intro p hp
      obtain ⟨q,hq,hqp⟩ := hinv p hp.2
      refine ⟨q,⟨hq.1,hq.2.1,?_⟩,hqp⟩
      apply hF.strictMonoOn.injOn (hcoord q hq).2 (hΓ _ (hcoord q hq).1)
      have he : (Ψ q).1 = (Ψ q).2 := hqp ▸ hp.1
      exact he.symm
  · exact hB0GAUGEFfDiffeo.2.2.2.2.2.2.1.prodMk_nhds
      hB0GAUGEFfDiffeo.2.2.2.2.2.2.1
  · apply Subset.antisymm
    · rintro _ ⟨q,hq,rfl⟩
      have hqP : q ∈ b0P n uIn Vflat := ⟨hq.1,hq.2.1,by rw [hq.2.2]; exact (b0Vchart_neg hq.2.1).le,
        by rw [hq.2.2]; exact hVflat.1.le⟩
      exact ⟨hmap q hqP,by change F q.2 = F 0; rw [hq.2.2]⟩
    · intro p hp
      obtain ⟨q,hq,hqp⟩ := hinv p hp.1
      refine ⟨q,⟨hq.1,hq.2.1,?_⟩,hqp⟩
      apply hF.strictMonoOn.injOn (hcoord q hq).2 hzero
      exact (congrArg Prod.snd hqp).trans hp.2
  · apply Subset.antisymm
    · rintro _ ⟨V,hV,rfl⟩
      have hVI : V ∈ Icc (b0VGamma n uIn) V0 :=
        ⟨hzero.1.trans hV.1,hV.2.trans hVflat.2⟩
      exact ⟨rfl,hF.strictMonoOn.monotoneOn hzero hVI hV.1,
        by have := hF.strictMonoOn.monotoneOn hVI hflat hV.2; dsimp [rIn]; linarith⟩
    · intro p hp
      have hpV : p.2 ∈ F '' Icc (b0VGamma n uIn) V0 :=
        hF.ordConnected'.out (mem_image_of_mem F hzero) (mem_image_of_mem F hflat)
          ⟨hp.2.1,by have := hp.2.2; dsimp [rIn] at this; linarith⟩
      let V := Function.invFunOn F (Icc (b0VGamma n uIn) V0) p.2
      have hVI := hF.mapsTo_inv hpV
      have hFV : F V = p.2 := hF.rightInvOn hpV
      refine ⟨V,⟨?_,?_⟩,Prod.ext hp.1.symm hFV⟩
      · apply (hF.strictMonoOn.le_iff_le hzero hVI).mp
        rw [hFV]; exact hp.2.1
      · apply (hF.strictMonoOn.le_iff_le hVI hflat).mp
        rw [hFV]
        have := hp.2.2
        dsimp [rIn] at this
        linarith

end Gauge

end CriticalCollapse.B0ChainB
