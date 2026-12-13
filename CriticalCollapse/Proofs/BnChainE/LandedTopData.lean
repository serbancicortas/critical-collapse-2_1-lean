module

public import CriticalCollapse.Proofs.BnChainE.CommonBackground
public import CriticalCollapse.Proofs.BnChainE.TopDataRegularity

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology DoubleNull B0 B0x287 Elem BnChainA

/-- Graph node BND-DATA.
The complete landed BNC-02 export supplies the actual background and
continuity of the actual inverse integral coordinate. Its fixed source
common chart is constructed explicitly, with the transformed lapse.
The conclusion is translated convergence of all three logarithmic top
data components through order two on the stated closed interval.
Every background, slope, chart, joint-jet and containment obligation is
discharged internally. Only the source sequence, positive widths and
nondegenerate compact interval are quantified after the fixed data. -/
theorem bndData_landed_background (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∃ Ω r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ ∧
    ∃ εStar > 0, ∃ κ₁ > 0,
    ∀ εFam ∈ Ioc 0 (min 1 (min εStar (eps1 uIn))),
    ∀ εa εb : ℝ, 0 < εa → εa < εb → εb < εFam →
    ∀ vStar ∈ Ioo (uEps εa) 0,
    ∀ Vsharp ∈ Icc 0 (κ₁*V0/2),
    let H := bnc01CommonCoordinate n vStar
    let J := Icc (b0VGamma n uIn) V0
    let G := Function.invFunOn H J
    let D := (fun p : ℝ × ℝ => (p.1,H p.2)) '' b0P n uIn V0
    let Ωξ := fun p : ℝ × ℝ => Ω (p.1,G p.2)/derivWithin H J (G p.2)
    let rξ := fun p : ℝ × ℝ => r (p.1,G p.2)
    let φξ := fun p : ℝ × ℝ => φ (p.1,G p.2)
    let X := fun ε => H (Function.invFunOn (bnTildeV n uIn V0 Ω r ε) (Icc 0 V0) Vsharp)
    ∀ (εn : ℕ → ℝ) (ε₀ δ θ : ℝ), ε₀ ∈ Icc εa εb →
    (∀ k, εn k ∈ Icc εa εb) → Tendsto εn atTop (𝓝 ε₀) →
    0 < δ → 0 < θ → uEps ε₀+δ/2 < X ε₀-θ →
    ∀ j ≤ 2, TendstoUniformlyOn
      (fun k => iteratedDerivWithin j
        (fun ξ => bndTopData D Ωξ rξ φξ (εn k) (ξ+(uEps (εn k)-uEps ε₀)))
        (Icc (uEps ε₀+δ/2) (X ε₀-θ)))
      (iteratedDerivWithin j (bndTopData D Ωξ rξ φξ ε₀)
        (Icc (uEps ε₀+δ/2) (X ε₀-θ)))
      atTop (Icc (uEps ε₀+δ/2) (X ε₀-θ)) := by
  obtain ⟨U,Vstar,κ,C,C_I,hU,hVstar,_hκ,_hC,_hCI,provide⟩ :=
    BnChainA.bnc02_from_landed_background n hn Λ hΛ
  refine ⟨min U (1/2),Vstar,lt_min hU (by norm_num),hVstar,?_⟩
  intro uIn V0 hu huIn hV0 hVstar
  obtain ⟨Ω,r,φ,hBG,εStar,hStar,κ₁,hκ₁,κ₂,_hκ₂,objects⟩ :=
    provide uIn V0 (hu.trans (min_le_left _ _)) huIn hV0 hVstar
  have hs := hBG.1.1
  have hslope := bndData_background_slope hn huIn hV0 hs
    (fun p hp => (hBG.2.1 p hp).2.1)
    (fun p hp => ((hBG.2.2.1 p hp).2).trans_le (hBG.2.2.1 p hp).1)
  refine ⟨Ω,r,φ,hs,εStar,hStar,κ₁,hκ₁,?_⟩
  intro εFam hFam εa εb ha hab hb vStar hvStar Vsharp hsharp H J G D Ωξ rξ φξ X
    εn ε₀ δ θ hε₀ hεn hlim hδ hθ hI
  have hn1 : 1 ≤ n := by omega
  have huIn1 : -1 < uIn := by
    have hh : |uIn| ≤ (1/2:ℝ) := hu.trans (min_le_right _ _)
    linarith [neg_abs_le uIn]
  have hεpos (ε : ℝ) (hε : ε ∈ Icc εa εb) : 0 < ε := ha.trans_le hε.1
  have hsmall (ε : ℝ) (hε : ε ∈ Icc εa εb) : uIn < uEps ε :=
    ((bn01_between_iff huIn huIn1 (hεpos ε hε)).mpr
      ((hε.2.trans_lt hb).trans_le
        (hFam.2.trans ((min_le_right _ _).trans (min_le_right _ _))))).1
  have hueStar (ε : ℝ) (hε : ε ∈ Icc εa εb) : uEps ε ≤ vStar := by
    exact (bn01_strictAntiOn.antitoneOn ha (hεpos ε hε) hε.1).trans hvStar.1.le
  have huStar : uIn < vStar := (hsmall εa ⟨le_rfl,hab.le⟩).trans hvStar.1
  have hAB : b0VGamma n uIn < V0 := (b0Vchart_neg (n := n) huIn).trans hV0
  have hH := (bnc01_common_compact_charts hn1 hvStar.2 hAB).1
  change IsIncrDiffeoOn 4 H G J (Icc (H (b0VGamma n uIn)) (H V0)) at hH
  have hglobal := bnc01_common_smooth hn1 hvStar.2
  have hcentre (ε : ℝ) (hε : ε ∈ Icc εa εb) : H (b0VGamma n (uEps ε))=uEps ε :=
    bnc01_common_centre hn1 hvStar.2 (hueStar ε hε)
  have hleft : H (b0VGamma n uIn)=uIn := bnc01_common_centre hn1 hvStar.2 huStar.le
  obtain ⟨_,_,_,hcharts,_,_⟩ := objects εFam hFam εa εb ha hab.le hb
  have hFreg (ε : ℝ) (hε : ε ∈ Icc εa εb) :
      ContDiffOn ℝ 4 (bnTildeV n uIn V0 Ω r ε) (Icc 0 V0) := by
    obtain ⟨_M,_hM,hh⟩ := hcharts.2.2.1
    exact (hh ε hε).2.1
  have hcut (ε : ℝ) (hε : ε ∈ Icc εa εb) :
      Function.invFunOn (bnTildeV n uIn V0 Ω r ε) (Icc 0 V0) Vsharp ∈ Icc 0 V0 := by
    have hmono : StrictMonoOn (bnTildeV n uIn V0 Ω r ε) (Icc 0 V0) := by
      apply (Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
        (show (Icc (0:ℝ) V0).Nontrivial from
          ⟨0,⟨le_rfl,hV0.le⟩,V0,⟨hV0.le,le_rfl⟩,hV0.ne⟩)
        (hFreg ε hε) (by norm_num) _).strictMonoOn
      intro V hV
      exact hκ₁.trans_le (hcharts.2.1 ε hε V hV).2.1
    have hlower := YClass.mul_sub_le_sub_of_le_deriv
      ((hFreg ε hε).differentiableOn (by norm_num))
      (fun V hV => (hcharts.2.1 ε hε V hV).2.1)
      (a := 0) le_rfl hV0.le le_rfl
    have hzero : bnTildeV n uIn V0 Ω r ε 0=0 := by simp [bnTildeV]
    simp only [hzero,sub_zero] at hlower
    have himage := (hFreg ε hε).continuousOn.image_Icc_of_monotoneOn hV0.le hmono.monotoneOn
    apply Function.invFunOn_mem
    change Vsharp ∈ (bnTildeV n uIn V0 Ω r ε) '' Icc 0 V0
    rw [himage,hzero]
    exact ⟨hsharp.1,hsharp.2.trans (by linarith only [hlower,mul_pos hκ₁ hV0])⟩
  have hX : ContinuousOn X (Icc εa εb) :=
    hglobal.1.continuous.continuousOn.comp (hcharts.2.2.2 Vsharp hsharp) (fun _ _ => mem_univ _)
  obtain ⟨hsξ,hslopeξ⟩ := bndData_common_background hn huIn hV0 hvStar.2 hs hslope
  have hwidth (ε : ℝ) (hε : ε ∈ Icc εa εb) : uEps ε < X ε := by
    rw [← hcentre ε hε]
    exact hglobal.2.1 ((b0Vchart_neg (n := n) (uEps_neg (hεpos ε hε))).trans_le (hcut ε hε).1)
  have hmap (ε : ℝ) (hε : ε ∈ Icc εa εb) (ξ : ℝ) (hξ : ξ ∈ Icc (uEps ε) (X ε)) :
      (uEps ε,ξ) ∈ D := by
    have hξJ : ξ ∈ Icc (H (b0VGamma n uIn)) (H V0) := by
      refine ⟨?_,hξ.2.trans (hglobal.2.1.monotone (hcut ε hε).2)⟩
      rw [hleft]
      exact (hsmall ε hε).le.trans hξ.1
    have hG := hH.rightInvOn hξJ
    have hGJ := hH.mapsTo_inv hξJ
    have hlow : b0VGamma n (uEps ε) ≤ G ξ := by
      apply hglobal.2.1.le_iff_le.mp
      change H (b0VGamma n (uEps ε)) ≤ H (G ξ)
      rw [hcentre ε hε,hG]
      exact hξ.1
    refine ⟨(uEps ε,G ξ),⟨(hsmall ε hε).le,uEps_neg (hεpos ε hε),hlow,hGJ.2⟩,?_⟩
    exact Prod.ext rfl hG
  exact bndData_from_background ha hab hε₀ hεn hlim hδ hθ hI hX
    hsξ.2.1 (hsξ.2.2.1.of_le (by norm_num))
    (hsξ.2.2.2.1.of_le (by norm_num)) (hsξ.2.2.2.2.1.of_le (by norm_num))
    (fun p hp => ⟨hsξ.2.2.2.2.2.1 p hp,hslopeξ p hp⟩) hwidth hmap

end CriticalCollapse.BnChainE
