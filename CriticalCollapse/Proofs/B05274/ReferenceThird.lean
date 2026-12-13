module

public import CriticalCollapse.Proofs.B03265.CornerReference

@[expose] public section
namespace CriticalCollapse.B05274
open Set B03265 GGGou2 Gcc258 Loc4 CentreExt SmallSet2.Unique

/-- Graph node BNC09-05, edge input (using L140–157):
the actual normalized Sigma reference has uniform third scalar and lapse
word bounds, supplied by landed BNC09-01S. -/
theorem bnc0905_reference_third {q Λ uIn εa εb ε ε₂ εStar : ℝ} {P : ℝ → Prop}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (Elem.eps1 uIn) ε₂ εStar P))
    (huIn : uIn < 0) (huIn1 : |uIn| < 1) (hε : ε ∈ Icc εa εb) :
    let η0 := bncCornerEta0 q Λ uIn εa εb
    let c := Elem.uEps ε
    let S := centreTriangle (c-η0) (c+η0)
    let X := bncCornerSigma q Λ uIn εa εb ε
    let K := bncKL3 (bncFamilyRadius q Λ εa) (bncA2 q εa) (bncA3 q εa)
    ∀ w : List Bool, w.length=3 → ∀ p ∈ S,
      |wordPartial S w (toNullField X.2.2) p| ≤ K ∧
      |wordPartial S w (toNullField X.2.1) p| ≤ K := by
  intro η0 c S X K
  obtain ⟨hη,hlo,htop,hwidth⟩ := bnc0903_reference_interval hΛ hab hJ huIn huIn1 hε
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,nf,nw,_⟩ :=
    bnc0901S hq hΛ hε hJ huIn1 (by positivity : 0<2*η0) hlo htop hwidth
  have hend : c-η0+2*η0=c+η0 := by ring
  rw [hend] at nf nw
  intro w hw p hp
  let d : Fin 3 → Bool := fun i => w[i.val]'(by omega)
  have hd : List.ofFn d=w := by
    apply List.ext_getElem
    · simp [hw]
    · intro i hi hj
      simp only [List.getElem_ofFn,d]
  have hf := nf d p hp
  have hω := nw d p hp
  rw [hd,bnc0903_foldr_word] at hf hω
  exact ⟨hf,hω⟩

end CriticalCollapse.B05274
