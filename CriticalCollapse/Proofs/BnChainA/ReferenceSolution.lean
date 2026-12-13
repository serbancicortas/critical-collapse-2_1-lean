module

public import CriticalCollapse.Proofs.BnChainA.NeighborhoodJets

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology GtCt14 Loc4 CentreExt B03265 Gcc258 SmallSet2.Unique

/-- Graph node BNC09-Rp-LOC, source reference solution
: the actual canonical Sigma solves
the full system at order three, has a regular normalized centre with
the prescribed logarithmic datum, and has strictly positive radius
off the centre. These are derived from landed BNC09-00/01S. -/
theorem bnc09RpLoc_reference_solution {q Λ uIn εa εb ε ε₂ εStar : ℝ} {P : ℝ → Prop}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (Elem.eps1 uIn) ε₂ εStar P))
    (huIn : uIn < 0) (huIn1 : |uIn| < 1) (hε : ε ∈ Icc εa εb) :
    let η0 := bncCornerEta0 q Λ uIn εa εb
    let c := Elem.uEps ε
    let S := centreTriangle (c-η0) (c+η0)
    let X := bncCornerSigma q Λ uIn εa εb ε
    IsDoubleNullSolution 3 Λ S (fun p => Real.exp (toNullField X.2.1 p))
      (toNullField X.1) (toNullField X.2.2) ∧
    (∀ t ∈ Icc (c-η0) (c+η0), toNullField X.1 (t,t)=0 ∧
      partialV S (toNullField X.1) (t,t)=1/2 ∧ toNullField X.2.1 (t,t)=0 ∧
      toNullField X.2.2 (t,t)=bncCentreDatum q ε t) ∧
    (∀ p ∈ S, p.1 < p.2 → 0 < toNullField X.1 p) := by
  intro η0 c S X
  obtain ⟨hη,hlo,htop,hwidth⟩ := bnc0903_reference_interval hΛ hab hJ huIn huIn1 hε
  obtain ⟨hF,hn2,_⟩ := bnc0901S_datumBounds hq hε hJ huIn1
    (by positivity : 0<2*η0) hlo htop
  have hd : 2*η0 ≤ Bnc238.delta14' (bncFamilyRadius q Λ εa) :=
    hwidth.trans (min_le_left _ _)
  obtain ⟨hX,cf,cw,cr⟩ := bnc0901S_sigma_spec hΛ (by positivity : 0<2*η0) hd hF hn2
  change X ∈ classUJ Λ (bncCentreDatum q ε) (c-η0) (2*η0) at hX
  change ContDiffOn ℝ 3 X.2.2 (deltaJ (c-η0) (2*η0)) at cf
  change ContDiffOn ℝ 3 X.2.1 (deltaJ (c-η0) (2*η0)) at cw
  change ContDiffOn ℝ 4 X.1 (deltaJ (c-η0) (2*η0)) at cr
  have hs := gtContC_nullSolution (k := 3) (by norm_num) hΛ
    (by positivity : 0<2*η0) hX cr cw cf
  have hc := LocexFrozen208.nullCentreData (by positivity : 0<2*η0) hX
  have hj (t : ℝ) (ht : t ∈ Icc (c-η0) (c-η0+2*η0)) :=
    GT14p2.gt14p_centre_first_jets (by linarith : c-η0<c-η0+2*η0)
      (gtCt14_waveSystem hΛ (by positivity : 0<2*η0) hX) hc ht
  have hp := (gtCt14_constraints hΛ (by positivity : 0<2*η0) hX).2.2
  have he : c-η0+2*η0=c+η0 := by ring
  rw [he] at hs hc hj hp
  refine ⟨hs,?_,hp⟩
  intro t ht
  have hd := hc t ht
  have hw : toNullField X.2.1 (t,t)=0 := by
    simpa only [Real.log_exp] using hd.2.2.1
  exact ⟨hd.1,(hj t ht).2.1,hw,hd.2.2.2.2.1⟩

end CriticalCollapse.BnChainA
