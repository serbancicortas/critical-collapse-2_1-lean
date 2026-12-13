module

public import CriticalCollapse.Proofs.BnChainA.ReferenceSolution
public import CriticalCollapse.Proofs.B03265.CornerFullSourceNorm

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set GtCt14 Loc4 Loc4b CentreExt B03265 Gcc258 SmallSet2.Unique Bnc238

/-- Graph node BNC09-Rp-LOC#marching, canonical reference controls
: the actual Sigma has the full
source low-order norm sum bounded by KL2 and radius at least (v-u)/4.
Both are derived from the landed centre ball on the original triangle. -/
theorem bnc09RpLoc_march_reference {q Λ uIn εa εb ε ε₂ εStar : ℝ} {P : ℝ → Prop}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (Elem.eps1 uIn) ε₂ εStar P))
    (huIn : uIn < 0) (huIn1 : |uIn| < 1) (hε : ε ∈ Icc εa εb) :
    let η0 := bncCornerEta0 q Λ uIn εa εb
    let c := Elem.uEps ε
    let S := centreTriangle (c-η0) (c+η0)
    let X := bncCornerSigma q Λ uIn εa εb ε
    Inv.fieldCkNorm 2 S (toNullField X.2.2)+
      Inv.fieldCkNorm 2 S (toNullField X.2.1)+
      Inv.fieldCkNorm 3 S (toNullField X.1) ≤ bncCornerKL2 q Λ εa ∧
    (∀ p ∈ S, (p.2-p.1)/4 ≤ toNullField X.1 p) := by
  intro η0 c S X
  obtain ⟨hη,hlo,htop,hwidth⟩ := bnc0903_reference_interval hΛ hab hJ huIn huIn1 hε
  obtain ⟨hF,hn2,_⟩ := bnc0901S_datumBounds hq hε hJ huIn1
    (by positivity : 0<2*η0) hlo htop
  have hd : 2*η0 ≤ delta14' (bncFamilyRadius q Λ εa) := hwidth.trans (min_le_left _ _)
  obtain ⟨hX,_,_,_⟩ := bnc0901S_sigma_spec hΛ (by positivity : 0<2*η0) hd hF hn2
  have hMF : 4*(1+|Λ|+fC2Norm (c-η0) (2*η0) (bncCentreDatum q ε)^2) ≤
      bncFamilyRadius q Λ εa := by
    have hh := pow_le_pow_left₀ (fC2Norm_nonneg (c-η0) (2*η0) (bncCentreDatum q ε)) hn2 2
    unfold bncFamilyRadius
    linarith
  have normBound := bnc0903_sigma_fullNorm hΛ (by positivity : 0<2*η0) hd hF hMF hX
  obtain ⟨_,_,_,radiusBound⟩ := bnc0901S_ball hΛ (by positivity : 0<2*η0) hd hF hMF hX
  have hend : c-η0+2*η0=c+η0 := by ring
  rw [hend] at normBound
  refine ⟨normBound,?_⟩
  intro p hp
  have hm : Inv.outgoingTracePoint p.1 p.2 ∈ deltaJ (c-η0) (2*η0) := by
    change 0 ≤ (p.2-p.1)/2 ∧ (p.2-p.1)/2 ≤ (2*η0)/2 ∧
      c-η0+(p.2-p.1)/2 ≤ (p.1+p.2)/2 ∧
      (p.1+p.2)/2 ≤ c-η0+2*η0-(p.2-p.1)/2
    change c-η0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ c+η0 at hp
    constructor
    · linarith [hp.2.1]
    constructor
    · linarith [hp.1,hp.2.2]
    constructor <;> linarith [hp.1,hp.2.2]
  have hh := radiusBound _ hm
  change ((p.2-p.1)/2)/2 ≤ X.1 ((p.2-p.1)/2,(p.1+p.2)/2) at hh
  change (p.2-p.1)/4 ≤ X.1 ((p.2-p.1)/2,(p.2+p.1)/2)
  rw [add_comm p.2 p.1]
  convert hh using 1
  ring

end CriticalCollapse.BnChainA
