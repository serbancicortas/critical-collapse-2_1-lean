module

public import CriticalCollapse.Proofs.BnChainA.NeighborhoodJets
public import CriticalCollapse.Proofs.LocexFrozen208.Final

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology GtCt14 Loc4 CentreExt B03265 Gcc258 SmallSet2.Unique Bnc238
open scoped ContDiff

/-- Graph node BN-06 / BNC09-Rp-LOC#marching:
the canonical logarithmic reference is smooth on its original closed
triangle. The lower bound for its datum radius is an analytic parameter
condition; the manuscript specialization is applied separately. -/
theorem bnc09RpLoc_reference_smooth {q Λ uIn εa εb ε ε₂ εStar : ℝ} {P : ℝ → Prop}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (Elem.eps1 uIn) ε₂ εStar P))
    (huIn : uIn < 0) (huIn1 : |uIn| < 1) (hε : ε ∈ Icc εa εb)
    (hA2 : 1 ≤ bncA2 q εa) :
    let η0 := bncCornerEta0 q Λ uIn εa εb
    let c := Elem.uEps ε
    let S := centreTriangle (c-η0) (c+η0)
    let X := bncCornerSigma q Λ uIn εa εb ε
    ContDiffOn ℝ ∞ (fun p => Real.exp (toNullField X.2.1 p)) S ∧
      ContDiffOn ℝ ∞ (toNullField X.1) S ∧ ContDiffOn ℝ ∞ (toNullField X.2.2) S := by
  intro η0 c S X
  obtain ⟨hη,hlo,htop,hwidth⟩ := bnc0903_reference_interval hΛ hab hJ huIn huIn1 hε
  have hδ : 0 < 2*η0 := by positivity
  obtain ⟨hF,hn2,_⟩ := bnc0901S_datumBounds hq hε hJ huIn1 hδ hlo htop
  let M := bncFamilyRadius q Λ εa
  have hM4 : 4 ≤ M := by dsimp [M,bncFamilyRadius]; nlinarith [abs_nonneg Λ,sq_nonneg (bncA2 q εa)]
  have hd : 2*η0 ≤ delta14' M := hwidth.trans (min_le_left _ _)
  obtain ⟨hX,_,_,_⟩ := bnc0901S_sigma_spec hΛ hδ hd hF hn2
  have hd14 : 2*η0 ≤ delta14 M := (delta14'_spec (by linarith) hd).1
  have hfirst : 2*η0 ≤ 1/(4*M) := hd14.trans (min_le_left _ _)
  have hδ1 : 2*η0 ≤ 1 := by
    have H := (delta14_properties hM4 hd14).2.1
    nlinarith
  have hδpow : 2*η0 ≤ (2*M)^(-(1/2:ℝ)) := by
    have hm : 0 < M := by linarith
    calc
      2*η0 ≤ 1/(4*M) := hfirst
      _ ≤ 1/(2*M) := by gcongr; linarith
      _ = (2*M)^(-1:ℝ) := by rw [Real.rpow_neg_one,one_div]
      _ ≤ (2*M)^(-(1/2:ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hκ : max 1 (fC2Norm (c-η0) (2*η0) (bncCentreDatum q ε)) ≤ bncA2 q εa :=
    max_le hA2 hn2
  have hM : 4*(1+|Λ|+(bncA2 q εa)^2) ≤ M := le_rfl
  have hFinf : ContDiffOn ℝ ∞ (bncCentreDatum q ε) (Icc (c-η0) (c-η0+2*η0)) := by
    apply contDiffOn_const.mul
    apply contDiffOn_id.neg.log
    intro t ht
    have hc : c < 0 := Elem.uEps_neg (hJ hε).1
    exact neg_ne_zero.mpr (ne_of_lt (lt_of_le_of_lt (ht.2.trans htop) (by linarith)))
  have hs := LocexFrozen208.localExistenceAtCenter_smoothnessByInduction hΛ hδ hκ hM
    (le_min hδ1 (le_min hd14 hδpow)) hFinf hX
  have he : c-η0+2*η0=c+η0 := by ring
  simpa only [he, S, X, bncCornerSigma, η0, c, centerTriangle, centreTriangle] using hs


/-- Graph node BN-06 / BNC09-Rp-LOC#marching:
the actual manuscript datum radius exceeds one for every n at least four
and every positive lower epsilon endpoint. This is proved from B0-PAR. -/
theorem bnc09RpLoc_actual_datum_radius {n : ℕ} (hn : 4 ≤ n)
    {εa : ℝ} (hεa : 0 < εa) : 1 ≤ bncA2 (Elem.b0c n) εa := by
  have hc := Elem.b0Par_c_pos n hn
  have hs := (Elem.b0Par_c_sq_mem n hn).1.1
  have hc2 : 1/2 ≤ Elem.b0c n := by nlinarith
  have h2 : 1 ≤ (2:ℝ)^(1+1/εa) := Real.one_le_rpow (by norm_num) (by positivity)
  have h4 : 1 ≤ (4:ℝ)^(1+1/εa) := Real.one_le_rpow (by norm_num) (by positivity)
  have hl : 0 ≤ (1+1/εa)*Real.log 2 := mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  unfold bncA2
  nlinarith

end CriticalCollapse.BnChainA
