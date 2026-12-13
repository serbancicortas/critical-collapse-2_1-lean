module

public import CriticalCollapse.Proofs.FrontierBNC.Convergence
public import CriticalCollapse.Proofs.FrontierBP.Background
public import CriticalCollapse.Proofs.BnChainE.DirectOnSourceSegment

@[expose] public section

namespace CriticalCollapse.FrontierW75

open Set Filter Topology B0 B0x287 B0ChainB BnChainA BnChainB BnChainD BnChainE
  Bnc181 Elem Eps290 Gcc258 Geom P51x289 YClass
set_option autoImplicit false

/-- Graph node BNC-07/route-direct (BN-CONTINUITY L.145–153). On the
standing backward family, the radial margin puts the inverse images in
one compact segment of the reference polygon. The two slope bounds
give convergence of the inverses, and the scalar composition converges
in the classical C² norm on the closed initial-radius interval. -/
theorem bnc07_routeDirect
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (eta : ℝ)
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ)))
    (C C_I C_H : ℝ) (hC : 0 < C) (hCI : 0 < C_I) (hCH : 1 ≤ C_H) :
    let κ := kappaLN n (b0c n) Λ
    ∃ U > 0, ∃ Vstar > 0,
    ∀ uIn ∈ Ioo (-U) 0, ∀ V0 ∈ Ioc (0 : ℝ) Vstar,
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    FrontierBP.IsB0Background n Λ κ C C_I uIn V0 Ω2 r φ →
    ∀ (B : ExteriorBackground 3 n Λ κ C_H uIn) (F : ExteriorAuxiliaryFamily B V0),
    localCkLimit 3 uIn V0 F.lapse Ω2 →
    localCkLimit 4 uIn V0 F.radius r →
    localCkLimit 3 uIn V0 F.scalar φ →
    ∃ δ > 0,
    let Wret := min (min 1 (κ/(2*C))*(4 : ℝ)^(-(b0c n^2+2))*V0/2) V0
    let rIn := r (uIn,Wret/2)
    ∀ (ε₂ : ℝ) (P : ℝ → Prop),
    let εFam := bncFamilyCutoff (eps1 uIn) ε₂ δ P
    ∀ ε₀ ∈ Ioo 0 εFam,
    let J₀ := Icc (ε₀/2) ((ε₀+εFam)/2)
    ∃ vStar ∈ Ioo (uEps (ε₀/2)) 0,
    let H := bnc01CommonCoordinate n vStar
    let Vcut := fun ε => Function.invFunOn (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) Wret
    let X := H ∘ Vcut
    let G := Function.invFunOn H (Icc (b0VGamma n uIn) V0)
    let Pbg := kM uIn (uEps (ε₀/2)) (H V0)
    let Ωbg := paperChartLapse (Icc uIn (H V0)) G Ω2
    let rbg := paperChartField G r
    let φbg := paperChartField G φ
    let D := fun ε => bnc04Domain uIn (uEps ε) (X ε)
    let datum := fun ε u => (1-ε)*phiCenterLog (b0c n) u
    let top := fun ε ξ =>
      let T := bndTopData Pbg Ωbg rbg φbg ε ξ
      ![Real.exp T.2.1, T.1, T.2.2]
    ∃ f : ℝ → Fin 3 → ℝ × ℝ → ℝ,
    (∀ ε ∈ J₀, IsDoubleNullSolution 3 Λ (D ε) (f ε 0) (f ε 1) (f ε 2) ∧
      (∀ p ∈ D ε, 0 < partialV (D ε) (f ε 1) p) ∧
      (∀ p ∈ D ε ∩ centerLine,
        f ε 1 p = 0 ∧ partialV (D ε) (f ε 1) p = 1/2 ∧ f ε 0 p = 1 ∧ f ε 2 p = datum ε p.1) ∧
      ∀ j, ∀ ξ ∈ Icc (uEps ε) (X ε), f ε j (uEps ε,ξ) = top ε ξ j) ∧
    ∀ μ > 0, (∀ ε ∈ J₀, rIn + μ ≤ f ε 1 (uIn,X ε)) →
    ∀ C_lower > 0, ∀ C_J > 0,
    let S : Set (ℝ × ℝ) := {uIn} ×ˢ Icc uIn (X ε₀ - μ/(4*C_J))
    (∀ ε ∈ J₀, ∀ p ∈ S ∩ D ε,
      C_lower⁻¹ ≤ partialV (D ε) (f ε 1) p ∧
      |partialV (D ε) (f ε 1) p| ≤ C_J) →
    ∀ (εn : ℕ → ℝ), (∀ k, εn k ∈ J₀) → Tendsto εn atTop (𝓝 ε₀) →
    let ξ := fun ε => Function.invFunOn (fun t => f ε 1 (uIn,t)) (Icc uIn (X ε))
    let d := fun ε => coneDatum uIn uIn (X ε) (f ε 1) (f ε 2)
    Tendsto (fun k => ckNorm 2 (rIn+μ/2) (ξ (εn k) - ξ ε₀)) atTop (𝓝 0) ∧
    Tendsto (fun k => ckNorm 2 rIn (d (εn k) - d ε₀)) atTop (𝓝 0) := by
  intro κ
  have hκ : 0 < κ := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
    dsimp [κ,kappaLN]
    positivity
  obtain ⟨U,hU,Vstar,hVstar,hConvergence⟩ :=
    FrontierBNC.bnc06_from_standing_development n hn Λ hΛ eta heta heta1 C C_I C_H hC hCI hCH
  obtain ⟨UF,hUF,hFits⟩ := bndThmp_canonical_cutoff_fits hn κ C hκ hC
  let U' := min U (min UF 1)
  refine ⟨U',lt_min hU (lt_min hUF zero_lt_one),Vstar,hVstar,?_⟩
  intro uIn hu V0 hV0 Ω2 r φ hBG B F hLΩ hLr hLφ
  have huU : uIn ∈ Ioo (-U) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans_lt hu.1,hu.2⟩
  have huF : |uIn| ≤ UF := by
    rw [abs_of_neg hu.2]
    exact (neg_lt.mp hu.1).le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hu1 : -1 < uIn :=
    (neg_le_neg ((min_le_right _ _).trans (min_le_right _ _))).trans_lt hu.1
  obtain ⟨δ,hδ,hSource⟩ := hConvergence uIn huU V0 hV0 Ω2 r φ hBG B F hLΩ hLr hLφ
  refine ⟨δ,hδ,?_⟩
  intro Wret rIn ε₂ P εFam ε₀ hε₀ J₀
  obtain ⟨vStar,hvStar,hMembers⟩ := hSource ε₂ P ε₀ hε₀
  refine ⟨vStar,hvStar,?_⟩
  intro H Vcut X G Pbg Ωbg rbg φbg D datum top
  obtain ⟨f,hFamily,hLimit⟩ := hMembers
  refine ⟨f,hFamily,?_⟩
  intro μ hμ hMargin C_lower _hLower C_J hCJ S _hSlope εn hSeq hεlim ξ d
  have hε₀J : ε₀ ∈ J₀ := ⟨by linarith [hε₀.1],by linarith [hε₀.2]⟩
  have hJ (ε : ℝ) (he : ε ∈ J₀) : ε ∈ Ioo 0 εFam :=
    ⟨by linarith [he.1,hε₀.1],by linarith [he.2,hε₀.2]⟩
  have hCut : εFam ≤ eps1 uIn := by
    dsimp [εFam,bncFamilyCutoff]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hSmall (ε : ℝ) (he : ε ∈ J₀) : uIn < uEps ε :=
    ((bn01_between_iff hu.2 hu1 (hJ ε he).1).mpr ((hJ ε he).2.trans_le hCut)).1
  have hFit (ε : ℝ) (he : ε ∈ J₀) : 0 ≤ Wret ∧ Wret ≤ bnTildeV n uIn V0 Ω2 r ε V0 := by
    have hLeOne := (hJ ε he).2.le.trans (bnc0901S_familyCutoff_le_one (eps1 uIn) ε₂ δ P)
    exact hFits (Λ := Λ) (C_I := C_I) huF hu.2 hV0.1 Ω2 r φ hBG ε
      ⟨(hJ ε he).1,le_min hLeOne ((hJ ε he).2.le.trans hCut)⟩
  have hBgSlope := bndData_background_slope hn hu.2 hV0.1 hBG.1.1
    (fun p hp => (hBG.2.1 p hp).2.1)
    (fun p hp => (hBG.2.2.1 p hp).2.trans_le (hBG.2.2.1 p hp).1)
  have hJwidth : ε₀/2 < (ε₀+εFam)/2 := by linarith only [hε₀.1,hε₀.2]
  obtain ⟨_,_,hXcont,_,hGeometry,_⟩ := bndStability_fixed_background_chart
    hn hu.2 hV0.1 hBG.1.1 hBgSlope (half_pos hε₀.1) hJwidth
    hSmall hvStar (hFit ε₀ hε₀J).1 (fun ε he => (hFit ε he).2)
  have hXlim : Tendsto (fun k => X (εn k)) atTop (𝓝 (X ε₀)) :=
    (hXcont ε₀ hε₀J).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hεlim,Eventually.of_forall hSeq⟩)
  have hW : 0 < Wret := by
    dsimp only [Wret]
    have hRatio : 0 < κ/(2*C) := div_pos hκ (by positivity)
    have hK := mul_pos (lt_min zero_lt_one hRatio)
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) (-(b0c n^2+2)))
    exact lt_min (half_pos (mul_pos hK hV0.1)) hV0.1
  have hR : 0 < rIn := by
    have hp : (uIn,Wret/2) ∈ regionExt uIn V0 :=
      ⟨le_rfl,hu.2,(half_pos hW).le,(half_le_self hW.le).trans (min_le_right _ _)⟩
    obtain ⟨hr1,hr2,hr3⟩ := hBG.2.2.2.1.2 _ hp
    exact (hr3.trans_le hr2).trans_le hr1
  have hWidth (ε : ℝ) (he : ε ∈ J₀) : uIn < X ε :=
    (hSmall ε he).trans (hGeometry ε he).2.1
  have hCone (ε : ℝ) (he : ε ∈ J₀) (t : ℝ) (ht : t ∈ Icc uIn (X ε)) :
      (uIn,t) ∈ D ε := ⟨le_rfl,(hSmall ε he).le,ht.1,ht.2⟩
  have hCenter (ε : ℝ) (he : ε ∈ J₀) : f ε 1 (uIn,uIn) = 0 :=
    ((hFamily ε he).2.2.1 _ ⟨hCone ε he _ ⟨le_rfl,(hWidth ε he).le⟩,rfl⟩).1
  have hPos (ε : ℝ) (he : ε ∈ J₀) (t : ℝ) (ht : t ∈ Icc uIn (X ε)) :=
    (hFamily ε he).2.1 _ (hCone ε he t ht)
  have hSlopeCont : ContinuousOn (fun t => |partialV (D ε₀) (f ε₀ 1) (uIn,t)|)
      (Icc uIn (X ε₀)) :=
    ((Calc.contDiffOn_partialV (hFamily ε₀ hε₀J).1.2.1
      (hFamily ε₀ hε₀J).1.2.2.2.1).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) (hCone ε₀ hε₀J)).abs
  obtain ⟨t,ht,hMax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (hWidth ε₀ hε₀J).le) hSlopeCont
  let M := max C_J |partialV (D ε₀) (f ε₀ 1) (uIn,t)|
  have hM : 0 < M := hCJ.trans_le (le_max_left _ _)
  have hBound (s : ℝ) (hs : s ∈ Icc uIn (X ε₀)) :
      |partialV (D ε₀) (f ε₀ 1) (uIn,s)| ≤ M :=
    (hMax hs).trans (le_max_right _ _)
  have hCompactLimit := hLimit εn hSeq hεlim
  obtain ⟨_,_,_,_,_,hInv,hData⟩ := bnc07_routeDirect_on_source_segment_of_inputs
    (Ωstar := f ε₀ 0) (rstar := f ε₀ 1) (φstar := f ε₀ 2)
    (hSmall ε₀ hε₀J) (hGeometry ε₀ hε₀J).2.1
    (fun k => hSmall (εn k) (hSeq k)) (fun k => (hGeometry (εn k) (hSeq k)).2.1)
    hXlim hR hμ hM (hFamily ε₀ hε₀J).1 (fun k => (hFamily (εn k) (hSeq k)).1)
    (hCenter ε₀ hε₀J) (fun k => hCenter (εn k) (hSeq k))
    (hPos ε₀ hε₀J) (fun k => hPos (εn k) (hSeq k)) hBound (hMargin ε₀ hε₀J) (by
      refine ⟨⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩,?_,?_⟩
      · intro σ hσ
        obtain ⟨τ,hτ,hτlim⟩ := hCompactLimit.2.1 σ hσ
        exact ⟨τ,hτ,fun Q hQ hSub => ⟨hτlim Q hQ hSub 0,hτlim Q hQ hSub 1,hτlim Q hQ hSub 2⟩⟩
      · intro Q hQ hSub
        have h := (hCompactLimit.2.2 Q hQ hSub).2
        exact ⟨h 0,h 1,h 2⟩)
  exact ⟨hInv,hData⟩

end CriticalCollapse.FrontierW75
