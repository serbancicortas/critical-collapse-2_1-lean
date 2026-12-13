module

public import CriticalCollapse.Proofs.BnChainA.MarchingApriori

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Bnc04b B03265 Gcc258 Loc4 CentreExt SmallSet2.Unique

/-- Graph node BNC09-Rp-LOC#marching, canonical induction controls
: the actual cone norm and base equality give the
source partial-rectangle norm and radius bounds. The cone norm is
transported by equality of actual traces, not supplied separately. -/
theorem bnc09RpLoc_march_control {q Λ uIn εa εb ε₂ εStar KC : ℝ} {P : ℝ → Prop}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (Elem.eps1 uIn) ε₂ εStar P))
    (huIn : uIn < 0) (huIn1 : |uIn| < 1) (hKC : 0 ≤ KC) :
    ∃ C : ℝ, 0 < C ∧ ∃ η2 : ℝ, 0 < η2 ∧
      η2 ≤ bncCornerEta0 q Λ uIn εa εb ∧
    ∀ H : ℝ, 0 < H → H ≤ η2/2 → ∀ ε ∈ Icc εa εb,
    ∀ ρ x : ℝ, 0 < ρ → ρ ≤ H → 0 < x → x ≤ H →
      let c := Elem.uEps ε
      let S := bncCornerSigma q Λ uIn εa εb ε
      let S' := fun p => (toNullField S.1 p,toNullField S.2.1 p,toNullField S.2.2 p)
      ∀ (rC ωC φC : ℝ → ℝ),
      let XL := fun v => (rC (v-c),ωC (v-c),φC (v-c))
      YClass.ckNorm 3 H φC+YClass.ckNorm 3 H ωC+YClass.ckNorm 4 H rC ≤ KC+1 →
      ∀ X : ℝ × ℝ → ℝ × ℝ × ℝ,
      IsDoubleNullSolution 3 Λ (bncMarchDomain c H ρ x)
        (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2) →
      EqOn X S' (Icc (c-H) c ×ˢ Icc c (c+ρ)) →
      (∀ v ∈ Icc c (c+H), X (c,v)=XL v) →
      Inv.fieldCkNorm 2 (Icc (c-x) c ×ˢ Icc c (c+H)) (fun p => (X p).2.2)+
        Inv.fieldCkNorm 2 (Icc (c-x) c ×ˢ Icc c (c+H)) (fun p => (X p).2.1)+
        Inv.fieldCkNorm 3 (Icc (c-x) c ×ˢ Icc c (c+H)) (fun p => (X p).1) ≤ C ∧
      (∀ p ∈ bncMarchDomain c H ρ x, (p.2-p.1)/4 ≤ (X p).1) := by
  obtain ⟨C,hC,η2,hη2,hη20,_,hEst⟩ := bnc09RpLoc_march_apriori hq hΛ hab hJ huIn huIn1 hKC
  refine ⟨C,hC,η2,hη2,hη20,?_⟩
  intro H hH hH2 ε hε ρ x hρ hρH hx hxH c S S' rC ωC φC XL hn X hX hb he
  have ht : ∀ y ∈ Icc 0 H, X (c,c+y)=(rC y,ωC y,φC y) := by
    intro y hy
    simpa only [XL,add_sub_cancel_left] using he (c+y) ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have heR : EqOn (fun y => (X (c,c+y)).1) rC (Icc 0 H) :=
    fun y hy => congrArg Prod.fst (ht y hy)
  have heW : EqOn (fun y => (X (c,c+y)).2.1) ωC (Icc 0 H) :=
    fun y hy => congrArg (fun t => t.2.1) (ht y hy)
  have heF : EqOn (fun y => (X (c,c+y)).2.2) φC (Icc 0 H) :=
    fun y hy => congrArg (fun t => t.2.2) (ht y hy)
  have norm : YClass.ckNorm 3 H (fun y => (X (c,c+y)).2.2)+
      YClass.ckNorm 3 H (fun y => (X (c,c+y)).2.1)+
      YClass.ckNorm 4 H (fun y => (X (c,c+y)).1) ≤ KC+1 := by
    rw [Bnc293.bnc09RpLoc_ckNorm_congr heR,Bnc293.bnc09RpLoc_ckNorm_congr heW,
      Bnc293.bnc09RpLoc_ckNorm_congr heF]
    exact hn
  have low := hEst H hH hH2 ε hε ρ x hρ hρH hx hxH X hX
    (fun p hp => ⟨congrArg Prod.fst (hb hp),congrArg (fun t => t.2.1) (hb hp),
      congrArg (fun t => t.2.2) (hb hp)⟩) norm
  exact ⟨low.1,low.2.2.2.2⟩

end CriticalCollapse.BnChainA
