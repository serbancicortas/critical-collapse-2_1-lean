module

public import CriticalCollapse.Proofs.Bnc293.ApproxExport
public import CriticalCollapse.Proofs.GtCore148.HigherWords

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology B03265 Bnc04b Gcc258 Loc4 Loc4b GtCt14 GGGou2 CentreExt SmallSet2.Unique

/-- Graph node BNC09-Rp-LOC#uniform-bounds, derivative bookkeeping
: equality on a set propagates to its frozen
within-domain derivative words. -/
theorem bnc09RpLoc_words_congr {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (he : EqOn f g D) (w : List Bool) : EqOn (wordPartial D w f) (wordPartial D w g) D := by
  induction w with
  | nil => exact he
  | cons d w ih =>
    cases d
    · exact fun p hp => Calc.partialV_congr ih hp
    · exact fun p hp => Calc.partialU_congr ih hp

/-- Graph node BNC09-Rp-LOC#uniform-bounds, actual neighbourhood
agreement: equality on the source base rectangle
implies every available jet agrees across the two original domains.
No transversal-jet agreement is assumed. -/
theorem bnc09RpLoc_words_agree_of_common_rectangle
    {D S R : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} {N : ℕ}
    (hD : UniqueDiffOn ℝ D) (hS : UniqueDiffOn ℝ S) (hR : UniqueDiffOn ℝ R)
    (hRD : R ⊆ D) (hRS : R ⊆ S)
    (hf : ContDiffOn ℝ N f D) (hg : ContDiffOn ℝ N g S) (he : EqOn f g R)
    (w : List Bool) (hw : w.length ≤ N) : EqOn (wordPartial D w f) (wordPartial S w g) R := by
  have hd := GtCore148.gt22_words_subset hRD hR hD w (hf.of_le (by exact_mod_cast hw))
  have hs := GtCore148.gt22_words_subset hRS hR hS w (hg.of_le (by exact_mod_cast hw))
  intro p hp
  exact (hd hp).symm.trans ((bnc09RpLoc_words_congr he w hp).trans (hs hp))

/-- Graph node BNC09-Rp-LOC#uniform-bounds, canonical reference
regularity (using BNC09-00/01S): all source
reference fields have the required classical regularity on the entire
closed centre triangle. -/
theorem bnc09RpLoc_reference_regular {q Λ uIn εa εb ε ε₂ εStar : ℝ} {P : ℝ → Prop}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (Elem.eps1 uIn) ε₂ εStar P))
    (huIn : uIn < 0) (huIn1 : |uIn| < 1) (hε : ε ∈ Icc εa εb) :
    let η0 := bncCornerEta0 q Λ uIn εa εb
    let c := Elem.uEps ε
    let S := centreTriangle (c-η0) (c+η0)
    let X := bncCornerSigma q Λ uIn εa εb ε
    UniqueDiffOn ℝ S ∧ ContDiffOn ℝ 4 (toNullField X.1) S ∧
      ContDiffOn ℝ 3 (toNullField X.2.1) S ∧ ContDiffOn ℝ 3 (toNullField X.2.2) S := by
  intro η0 c S X
  obtain ⟨hη,hlo,htop,hwidth⟩ := bnc0903_reference_interval hΛ hab hJ huIn huIn1 hε
  obtain ⟨hF,hn2,-⟩ := bnc0901S_datumBounds hq hε hJ huIn1 (by positivity : 0<2*η0) hlo htop
  have hd : 2*η0 ≤ Bnc238.delta14' (bncFamilyRadius q Λ εa) := hwidth.trans (min_le_left _ _)
  obtain ⟨hX,cf,cw,cr⟩ := bnc0901S_sigma_spec hΛ (by positivity : 0<2*η0) hd hF hn2
  have rf := gtCt14Uniqueness_nullRegular cr
  have wf := gtCt14Uniqueness_nullRegular cw
  have pf := gtCt14Uniqueness_nullRegular cf
  have hs := gtContC_nullSolution (k := 3) (by norm_num) hΛ
    (by positivity : 0<2*η0) hX cr cw cf
  have hend : c-η0+2*η0=c+η0 := by ring
  rw [hend] at rf wf pf hs
  exact ⟨hs.2.1,rf,wf,pf⟩

/-- Graph node BNC09-Rp-LOC#uniform-bounds, source E1 agreement
: the actual equality on Sigma0 gives all order-three
E1 jets required by landed BNC09-05, including transverse derivatives. -/
theorem bnc09RpLoc_E1_jets_of_base
    {c H η0 ρ : ℝ} (hH : 0 < H) (hρ : 0 < ρ) (hHη : H ≤ η0) (hρH : ρ ≤ H)
    {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (bncQuadrant c H))
    (hg : ContDiffOn ℝ 3 g (centreTriangle (c-η0) (c+η0)))
    (he : EqOn f g (Icc (c-H) c ×ˢ Icc c (c+ρ))) :
    ∀ u ∈ Icc (c-H) c, ∀ w : List Bool, w.length ≤ 3 →
      wordPartial (bncQuadrant c H) w f (u,c)=
        wordPartial (centreTriangle (c-η0) (c+η0)) w g (u,c) := by
  let R := Icc (c-H) c ×ˢ Icc c (c+ρ)
  have hR : UniqueDiffOn ℝ R :=
    (uniqueDiffOn_Icc (by linarith : c-H<c)).prod
      (uniqueDiffOn_Icc (by linarith : c<c+ρ))
  have hD : UniqueDiffOn ℝ (bncQuadrant c H) :=
    (uniqueDiffOn_Icc (by linarith : c-H<c)).prod
      (uniqueDiffOn_Icc (by linarith : c<c+H))
  have hS : UniqueDiffOn ℝ (centreTriangle (c-η0) (c+η0)) :=
    uniqueDiffOn_centreTriangle (by linarith)
  have hRD : R ⊆ bncQuadrant c H := by
    intro p hp
    exact ⟨hp.1,⟨hp.2.1,by linarith [hp.2.2]⟩⟩
  have hRS : R ⊆ centreTriangle (c-η0) (c+η0) := by
    intro p hp
    exact ⟨by linarith [hp.1.1],hp.1.2.trans hp.2.1,by linarith [hp.2.2]⟩
  intro u hu w hw
  exact bnc09RpLoc_words_agree_of_common_rectangle hD hS hR hRD hRS hf hg he w hw
    ⟨hu,le_rfl,by linarith⟩

end CriticalCollapse.BnChainA
