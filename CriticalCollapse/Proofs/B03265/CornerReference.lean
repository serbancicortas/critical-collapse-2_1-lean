module

public import CriticalCollapse.Proofs.B03265.CornerSourceNorm
public import CriticalCollapse.Proofs.Gcc258.Agreement

@[expose] public section
namespace CriticalCollapse.B03265
open Set Loc4 Loc4b GtCt14 SmallSet2.Unique CentreExt Gcc258 Bnc238

/--: the source's fixed compact-family corner width. -/
noncomputable def bncCornerEta0 (q Λ uIn εa εb : ℝ) : ℝ :=
  min (bncLeftWidth q Λ uIn εa εb/2) (|Elem.uEps εa|/2)

/--: the actual source reference solution S_epsilon,
selected on the symmetric interval about u_epsilon. -/
noncomputable def bncCornerSigma (q Λ uIn εa εb ε : ℝ) : Triple :=
  bncSigma Λ (bncCentreDatum q ε)
    (Elem.uEps ε-bncCornerEta0 q Λ uIn εa εb) (2*bncCornerEta0 q Λ uIn εa εb)

/--: a uniform source low-order bound after the
null-coordinate conversion. The radius contributes factor 8 and each
scalar/lapse contributes factor 4 to the sum convention. -/
noncomputable def bncCornerKL2 (q Λ εa : ℝ) : ℝ := 16*(bncFamilyRadius q Λ εa+1)

/-- Graph node BNC09-03, reference interval: the
source compact-family cutoff makes eta0 positive and every reference
interval admissible for landed BNC09-01S. -/
theorem bnc0903_reference_interval {q Λ uIn εa εb ε ε₂ εStar : ℝ} {P : ℝ → Prop}
    (_hΛ : Λ < 0) (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (Elem.eps1 uIn) ε₂ εStar P))
    (huIn : uIn < 0) (huIn1 : |uIn| < 1) (hε : ε ∈ Icc εa εb) :
    0 < bncCornerEta0 q Λ uIn εa εb ∧
      uIn ≤ Elem.uEps ε-bncCornerEta0 q Λ uIn εa εb ∧
      (Elem.uEps ε-bncCornerEta0 q Λ uIn εa εb)+2*bncCornerEta0 q Λ uIn εa εb ≤ Elem.uEps ε/2 ∧
      2*bncCornerEta0 q Λ uIn εa εb ≤ bncLeftWidth q Λ uIn εa εb := by
  obtain ⟨hεa,hεb1⟩ := bnc0901S_compact_upper hab hJ
  have hεb : 0 < εb := hεa.trans_le hab
  have hε0 : 0 < ε := hεa.trans_le hε.1
  have hcut : bncFamilyCutoff (Elem.eps1 uIn) ε₂ εStar P ≤ Elem.eps1 uIn := by
    unfold bncFamilyCutoff
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have heps1 : εb < Elem.eps1 uIn := ((hJ ⟨hab,le_rfl⟩).2).trans_le hcut
  have hmargin : uIn < Elem.uEps εb :=
    ((Elem.bn01_between_iff huIn (by linarith [neg_abs_le uIn]) hεb).mpr heps1).1
  have hM : 4 ≤ bncFamilyRadius q Λ εa := by
    unfold bncFamilyRadius
    nlinarith [abs_nonneg Λ,sq_nonneg (bncA2 q εa)]
  have hwidth : 0 < bncLeftWidth q Λ uIn εa εb :=
    lt_min (Bnc255.bnc0900_constants hM).1 (sub_pos.mpr hmargin)
  have ha0 := Elem.uEps_neg hεa
  have hη : 0 < bncCornerEta0 q Λ uIn εa εb := by
    unfold bncCornerEta0
    exact lt_min (by positivity) (by have := abs_pos.mpr ha0.ne; positivity)
  have hηL : 2*bncCornerEta0 q Λ uIn εa εb ≤ bncLeftWidth q Λ uIn εa εb := by
    have := min_le_left (bncLeftWidth q Λ uIn εa εb/2) (|Elem.uEps εa|/2)
    change 2*min _ _ ≤ _
    linarith
  have hηa : bncCornerEta0 q Λ uIn εa εb ≤ |Elem.uEps εa|/2 := min_le_right _ _
  have hLo := (Elem.bn01_strictAntiOn.antitoneOn hε0 hεb hε.2)
  have hHi := (Elem.bn01_strictAntiOn.antitoneOn hεa hε0 hε.1)
  have hLM : bncLeftWidth q Λ uIn εa εb ≤ Elem.uEps εb-uIn := min_le_right _ _
  rw [abs_of_neg ha0] at hηa
  exact ⟨hη,by linarith,by linarith,hηL⟩

/-- Graph node BNC09-03, actual source bounds and normalization
: the actual compact-family Sigma
has uniform null C² scalar/lapse bounds and the normalized radius jets.
These facts are proved from landed source data and are not root premises. -/
theorem bnc0903_reference_spec {q Λ uIn εa εb ε ε₂ εStar : ℝ} {P : ℝ → Prop}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (Elem.eps1 uIn) ε₂ εStar P))
    (huIn : uIn < 0) (huIn1 : |uIn| < 1) (hε : ε ∈ Icc εa εb) :
    let η0 := bncCornerEta0 q Λ uIn εa εb
    let c := Elem.uEps ε
    let S := centreTriangle (c-η0) (c+η0)
    let X := bncCornerSigma q Λ uIn εa εb ε
    IsDoubleNullSolution 2 Λ S (fun p => Real.exp (toNullField X.2.1 p))
      (toNullField X.1) (toNullField X.2.2) ∧
    Inv.fieldCkNorm 2 S (toNullField X.2.2) ≤ bncCornerKL2 q Λ εa ∧
    Inv.fieldCkNorm 2 S (fun p => Real.log (Real.exp (toNullField X.2.1 p))) ≤ bncCornerKL2 q Λ εa ∧
    toNullField X.1 (c,c)=0 ∧
    partialU S (toNullField X.1) (c,c)=-(1/2:ℝ) ∧
    partialV S (toNullField X.1) (c,c)=(1/2:ℝ) := by
  intro η0 c S X
  obtain ⟨hη,hlo,htop,hwidth⟩ := bnc0903_reference_interval hΛ hab hJ huIn huIn1 hε
  obtain ⟨hεa,hεb⟩ := bnc0901S_compact_upper hab hJ
  obtain ⟨hF,hn2,hn3⟩ := bnc0901S_datumBounds hq hε hJ huIn1 (by positivity : 0<2*η0) hlo htop
  have hM : 4 ≤ bncFamilyRadius q Λ εa := by
    unfold bncFamilyRadius
    nlinarith [abs_nonneg Λ,sq_nonneg (bncA2 q εa)]
  have hd : 2*η0 ≤ delta14' (bncFamilyRadius q Λ εa) := hwidth.trans (min_le_left _ _)
  have hMF : 4*(1+|Λ|+fC2Norm (c-η0) (2*η0) (bncCentreDatum q ε)^2) ≤ bncFamilyRadius q Λ εa := by
    have H := pow_le_pow_left₀ (fC2Norm_nonneg _ _ _) hn2 2
    unfold bncFamilyRadius
    linarith
  obtain ⟨hX,cf,cw,cr⟩ := bnc0901S_sigma_spec hΛ (by positivity : 0<2*η0) hd hF hn2
  have hn := bnc0903_sigma_c2Norm hΛ (by positivity : 0<2*η0) hd hF hMF hX
  have hs := gtContC_nullSolution (k := 2) (by norm_num) hΛ (by positivity : 0<2*η0) hX
    (cr.of_le (by norm_num)) (cw.of_le (by norm_num)) (cf.of_le (by norm_num))
  have he : c-η0+2*η0=c+η0 := by ring
  have hc := LocexFrozen208.nullCentreData (by positivity : 0<2*η0) hX
  have jets := GT14p2.gt14p_centre_first_jets (by linarith : c-η0<c-η0+2*η0)
    (gtCt14_waveSystem hΛ (by positivity : 0<2*η0) hX) hc (t := c) ⟨by linarith,by linarith⟩
  have hzero := (hc c ⟨by linarith,by linarith⟩).1
  rw [he] at hs hn jets
  have hKL : 4*(bncFamilyRadius q Λ εa+1) ≤ bncCornerKL2 q Λ εa := by
    unfold bncCornerKL2
    linarith
  refine ⟨hs,hn.1.trans hKL,?_,hzero,jets.1,jets.2.1⟩
  change Inv.fieldCkNorm 2 S (fun p => Real.log (Real.exp (toNullField X.2.1 p))) ≤ _
  simp only [Real.log_exp]
  exact hn.2.trans hKL

end CriticalCollapse.B03265
