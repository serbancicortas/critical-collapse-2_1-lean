module

public import CriticalCollapse.Proofs.BnChainA.MarchingConstruction
public import CriticalCollapse.Proofs.BnChainA.MarchingControl
public import CriticalCollapse.Proofs.BnChainA.MarchingCone

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Bnc04b B03265 Gcc258 Loc4 CentreExt SmallSet2.Unique

/-- Graph node BNC09-Rp-LOC#marching, canonical source application
. The complete finite strip induction constructs
the approximant for any step-1 cone data. The common width and C2Q
are fixed before epsilon and the data. Reference bounds, every partial
rectangle estimate, both Ray constraints, all GT-10 edge norm inputs,
both overlaps and termination are discharged inside the construction.
The cone inputs here are analytic data, not a renamed predecessor. -/
theorem bnc09RpLoc_canonical_marching {q Λ uIn εa εb ε₂ εStar KC : ℝ} {P : ℝ → Prop}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (Elem.eps1 uIn) ε₂ εStar P))
    (huIn : uIn < 0) (huIn1 : |uIn| < 1) (hKC : 0 ≤ KC) :
    ∃ C : ℝ, 0 < C ∧ ∃ η2 : ℝ, 0 < η2 ∧
      η2 ≤ bncCornerEta0 q Λ uIn εa εb ∧
    ∀ H : ℝ, 0 < H → H ≤ η2/2 → ∀ ε ∈ Icc εa εb,
    ∀ ρ : ℝ, 0 < ρ → ρ < H →
      let c := Elem.uEps ε
      let S := bncCornerSigma q Λ uIn εa εb ε
      ∀ rC ωC φC : ℝ → ℝ,
      ContDiffOn ℝ 4 rC (Icc 0 H) → ContDiffOn ℝ 3 ωC (Icc 0 H) →
      ContDiffOn ℝ 3 φC (Icc 0 H) →
      (∀ y ∈ Icc 0 ρ, rC y=toNullField S.1 (c,c+y) ∧
        ωC y=toNullField S.2.1 (c,c+y) ∧ φC y=toNullField S.2.2 (c,c+y)) →
      YClass.ckNorm 3 H φC+YClass.ckNorm 3 H ωC+YClass.ckNorm 4 H rC ≤ KC+1 →
      (∀ y ∈ Icc 0 H, 1/4 ≤ derivWithin rC (Icc 0 H) y) →
      (∀ y ∈ Icc 0 H, derivWithin ωC (Icc 0 H) y*derivWithin rC (Icc 0 H) y =
        derivWithin (derivWithin rC (Icc 0 H)) (Icc 0 H) y+
          rC y*(derivWithin φC (Icc 0 H) y*derivWithin φC (Icc 0 H) y)) →
      ∃ X : ℝ × ℝ → ℝ × ℝ × ℝ,
        IsDoubleNullSolution 3 Λ (bncQuadrant c H)
          (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2) ∧
        (∀ p ∈ Icc (c-H) c ×ˢ Icc c (c+ρ),
          (X p).1=toNullField S.1 p ∧ (X p).2.1=toNullField S.2.1 p ∧
          (X p).2.2=toNullField S.2.2 p) ∧
        (∀ y ∈ Icc 0 H, (X (c,c+y)).1=rC y ∧
          (X (c,c+y)).2.1=ωC y ∧ (X (c,c+y)).2.2=φC y) ∧
        Inv.fieldCkNorm 2 (bncQuadrant c H) (fun p => (X p).2.2)+
          Inv.fieldCkNorm 2 (bncQuadrant c H) (fun p => (X p).2.1)+
          Inv.fieldCkNorm 3 (bncQuadrant c H) (fun p => (X p).1) ≤ C ∧
        (∀ p ∈ bncQuadrant c H, (p.2-p.1)/4 ≤ (X p).1) := by
  obtain ⟨C,hC,η2,hη2,hη20,hEst⟩ := bnc09RpLoc_march_control hq hΛ hab hJ huIn huIn1 hKC
  refine ⟨C,hC,η2,hη2,hη20,?_⟩
  intro H hH hH2 ε hε ρ hρ hρH c S rC ωC φC cr cw cp hnear hn hslope hray
  let η0 := bncCornerEta0 q Λ uIn εa εb
  let T := centreTriangle (c-η0) (c+η0)
  let S' := fun p => (toNullField S.1 p,toNullField S.2.1 p,toNullField S.2.2 p)
  let XL := fun v => (rC (v-c),ωC (v-c),φC (v-c))
  have hHη : H ≤ η0 := by linarith
  obtain ⟨hS,hcentre,_⟩ := bnc09RpLoc_reference_solution hq hΛ hab hJ huIn huIn1 hε
  obtain ⟨hnS,hrS⟩ := bnc09RpLoc_march_reference hq hΛ hab hJ huIn huIn1 hε
  have hη : 0 < η0 := hH.trans_le hHη
  have r0 : rC 0=0 := by
    have hz := (hnear 0 ⟨le_rfl,hρ.le⟩).1
    simp only [add_zero] at hz
    exact hz.trans (hcentre c ⟨by linarith,by linarith⟩).1
  obtain ⟨hXL,hrXL,hXLr,hRay,hXLnorm⟩ := bnc09RpLoc_march_cone hρ hρH cr cw cp r0 hn hslope hray
  have hST : Icc (c-H) c ×ˢ Icc c (c+ρ) ⊆ T := by
    intro p hp
    exact ⟨by linarith [hp.1.1],hp.1.2.trans hp.2.1,by linarith [hp.2.2]⟩
  have near : ∀ v ∈ Icc c (c+ρ), S' (c,v)=XL v := by
    intro v hv
    have he := hnear (v-c) ⟨by linarith [hv.1],by linarith [hv.2]⟩
    simp only [add_sub_cancel] at he
    exact Prod.ext he.1.symm (Prod.ext he.2.1.symm he.2.2.symm)
  have KLpos : 0 ≤ bncCornerKL2 q Λ εa := by unfold bncCornerKL2 bncFamilyRadius; positivity
  obtain ⟨X,hX,hb,he,hnX,hrX⟩ := bnc09RpLoc_marching_construction (T := T) (S := S') (XL := XL) hρ hρH hC.le KLpos hKC
    (LocPos.isCompact_centreTriangle _ _) hS.2.1
    (fun p hp => mem_closure_interior_centreTriangle (by linarith) hp)
    hS hST hnS hrS near hXL hrXL hXLr hRay hXLnorm
    (fun x hx hxH X hX hb he => hEst H hH hH2 ε hε ρ x hρ hρH.le hx hxH
      rC ωC φC hn X hX hb he)
  refine ⟨X,hX,?_,?_,hnX,hrX⟩
  · intro p hp
    exact ⟨congrArg Prod.fst (hb hp),congrArg (fun t => t.2.1) (hb hp),
      congrArg (fun t => t.2.2) (hb hp)⟩
  · intro y hy
    have ht := he (c+y) ⟨by linarith [hy.1],by linarith [hy.2]⟩
    simp only [XL,add_sub_cancel_left] at ht
    exact ⟨congrArg Prod.fst ht,congrArg (fun t => t.2.1) ht,congrArg (fun t => t.2.2) ht⟩

end CriticalCollapse.BnChainA
