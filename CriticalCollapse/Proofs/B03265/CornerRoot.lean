module

public import CriticalCollapse.Proofs.B03265.CornerFamilyEstimate
public import CriticalCollapse.Proofs.B03265.CornerReference

@[expose] public section
namespace CriticalCollapse.B03265
open Set Loc4 CentreExt Gcc258 GGGou2 SmallSet2.Unique

/-- Graph node BNC09-03 (graph NOTE
correcting the order-one loop to 0.684): for the actual compact parameter
family and its normalized Sigma reference, choose C2Q and eta2 before
epsilon, the rectangle and solution. Order-two E1 agreement and C³/C⁴
E2 data imply the four stated estimates directly. The width is below the
actual uniform AXC uniqueness cutoff for max(C2Q,KL2). No quantitative
solution, transport, bootstrap, or corner-initialization premise is added. -/
theorem bnc0903 {q Λ uIn εa εb ε₂ εStar KC : ℝ} {P : ℝ → Prop}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (Elem.eps1 uIn) ε₂ εStar P))
    (huIn : uIn < 0) (huIn1 : |uIn| < 1) (hKC : 0 ≤ KC) :
    ∃ C : ℝ, 0 < C ∧ ∃ η2 : ℝ, 0 < η2 ∧
      η2 ≤ bncCornerEta0 q Λ uIn εa εb ∧
      η2 ≤ cornerUniquenessSize Λ (max C (bncCornerKL2 q Λ εa)) ∧
    ∀ ε ∈ Icc εa εb, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y ≤ η2 →
      let c := Elem.uEps ε
      let η0 := bncCornerEta0 q Λ uIn εa εb
      let S := centreTriangle (c-η0) (c+η0)
      let X := bncCornerSigma q Λ uIn εa εb ε
      ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (cornerNullRectangle c x y) Ω2 r φ →
      (∀ u ∈ Icc (c-x) c, ∀ w : List Bool, w.length ≤ 2 →
        wordPartial (cornerNullRectangle c x y) w r (u,c)=wordPartial S w (toNullField X.1) (u,c) ∧
        wordPartial (cornerNullRectangle c x y) w (fun p => Real.log (Ω2 p)) (u,c)=
          wordPartial S w (toNullField X.2.1) (u,c) ∧
        wordPartial (cornerNullRectangle c x y) w φ (u,c)=wordPartial S w (toNullField X.2.2) (u,c)) →
      ContDiffOn ℝ 3 (fun t => φ (c,c+t)) (Icc 0 y) →
      ContDiffOn ℝ 3 (fun t => Real.log (Ω2 (c,c+t))) (Icc 0 y) →
      ContDiffOn ℝ 4 (fun t => r (c,c+t)) (Icc 0 y) →
      YClass.ckNorm 3 y (fun t => φ (c,c+t))+
        YClass.ckNorm 3 y (fun t => Real.log (Ω2 (c,c+t)))+
        YClass.ckNorm 4 y (fun t => r (c,c+t)) ≤ KC+1 →
      Inv.fieldCkNorm 2 (cornerNullRectangle c x y) φ+
        Inv.fieldCkNorm 2 (cornerNullRectangle c x y) (fun p => Real.log (Ω2 p))+
        Inv.fieldCkNorm 3 (cornerNullRectangle c x y) r ≤ C ∧
      (∀ p ∈ cornerNullRectangle c x y,
        (1/4:ℝ) ≤ -partialU (cornerNullRectangle c x y) r p ∧
        -partialU (cornerNullRectangle c x y) r p ≤ 1 ∧
        (1/4:ℝ) ≤ partialV (cornerNullRectangle c x y) r p ∧
        partialV (cornerNullRectangle c x y) r p ≤ 1) ∧
      (∀ p ∈ cornerNullRectangle c x y, (p.2-p.1)/4 ≤ r p) ∧
      (∀ p ∈ cornerNullRectangle c x y, C⁻¹ ≤ Ω2 p ∧ Ω2 p ≤ C) := by
  have hKL : 0 ≤ bncCornerKL2 q Λ εa := by
    unfold bncCornerKL2 bncFamilyRadius
    positivity
  obtain ⟨C,hC,H⟩ := bnc0903_of_uniform_source Λ (bncCornerKL2 q Λ εa) KC hΛ hKL hKC
  have hεa : εa ∈ Icc εa εb := ⟨le_rfl,hab⟩
  have hη0 := (bnc0903_reference_interval (q := q) hΛ hab hJ huIn huIn1 hεa).1
  obtain ⟨η2,hη2,hη20,hη2u,Hη⟩ := H (bncCornerEta0 q Λ uIn εa εb) hη0
  refine ⟨C,hC,η2,hη2,hη20,hη2u,?_⟩
  intro ε hε x y hx hy hs c η0 S X Ω2 r φ hX he hftr hwtr hrtr htr
  obtain ⟨hS,nf,nw,hr0,hU,hV⟩ := bnc0903_reference_spec hq hΛ hab hJ huIn huIn1 hε
  have hES : ∀ u ∈ Icc (c-x) c, (u,c) ∈ S := by
    intro u hu
    have hxη : x ≤ η0 := by linarith
    exact ⟨by linarith [hu.1],hu.2,by linarith [hη0]⟩
  apply Hη (Icc εa εb) isCompact_Icc ε hε c x y hx hy hs S
    (fun p => Real.exp (toNullField X.2.1 p)) (toNullField X.1) (toNullField X.2.2)
    Ω2 r φ hS (LocPos.isCompact_centreTriangle _ _)
    (fun p hp => mem_closure_interior_centreTriangle (by linarith [hη0]) hp)
    nf nw hr0 hU hV hES hX
  · simpa only [Real.log_exp] using he
  · exact hftr
  · exact hwtr
  · exact hrtr
  · exact htr

end CriticalCollapse.B03265
