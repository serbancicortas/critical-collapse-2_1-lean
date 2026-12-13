module

public import CriticalCollapse.Proofs.BnChainA.MixedConstruction

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology Bnc04b Bnc181 B03265 Gcc258 Loc4 CentreExt SmallSet2.Unique GGGou2

/-- Graph node BNC09-Rp-LOC, assembly of actual pointwise families
. Only actual approximants are supplied; the common
limit width is chosen before the family and its epsilon-dependent
starting index. Choice extends the family outside J without adding any
regularity hypothesis there. Every mixed-domain root clause is retained. -/
theorem bnc09RpLoc_assemble_actual_families
    {q Λ uIn εa εb ε₂ εStar C H : ℝ} {P : ℝ → Prop}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (Elem.eps1 uIn) ε₂ εStar P))
    (huIn : uIn < 0) (huIn1 : |uIn| < 1) (hC : 0 ≤ C) (hH : 0 < H)
    (hH0 : H ≤ bncCornerEta0 q Λ uIn εa εb) :
    ∃ (δ : ℝ) (_hδ : 0 < δ), δ ≤ H ∧
    ∀ rC ωC φC : ℝ → ℝ → ℝ,
    (∀ ε ∈ Icc εa εb, ContDiffOn ℝ 4 (rC ε) (Icc 0 H)) →
    (∀ ε ∈ Icc εa εb, ContDiffOn ℝ 3 (ωC ε) (Icc 0 H)) →
    (∀ ε ∈ Icc εa εb, ContDiffOn ℝ 3 (φC ε) (Icc 0 H)) →
    (∀ ε ∈ Icc εa εb,
      let c := Elem.uEps ε
      let S := bncCornerSigma q Λ uIn εa εb ε
      let S' := fun p => (toNullField S.1 p,toNullField S.2.1 p,toNullField S.2.2 p)
      ∃ (n₀ : ℕ) (X : ℕ → ℝ × ℝ → ℝ × ℝ × ℝ),
        (∀ n ≥ n₀,
          IsDoubleNullSolution 3 Λ (bncQuadrant c H)
            (fun p => Real.exp (X n p).2.1) (fun p => (X n p).1) (fun p => (X n p).2.2) ∧
          Inv.fieldCkNorm 3 (bncQuadrant c H) (fun p => (X n p).2.2)+
            Inv.fieldCkNorm 3 (bncQuadrant c H) (fun p => (X n p).2.1)+
            Inv.fieldCkNorm 4 (bncQuadrant c H) (fun p => (X n p).1) ≤ C ∧
          (∃ ρ, 0 < ρ ∧ ρ ≤ H ∧ EqOn (X n) S' (Icc (c-H) c ×ˢ Icc c (c+ρ)))) ∧
        Tendsto (fun n => YClass.ckNorm 3 H ((fun y => (X n (c,c+y)).2.2)-φC ε)+
          YClass.ckNorm 4 H ((fun y => (X n (c,c+y)).1)-rC ε)+
          YClass.ckNorm 3 H ((fun y => (X n (c,c+y)).2.1)-ωC ε)) atTop (𝓝 0)) →
    ∀ ε ∈ Icc εa εb,
    let c := Elem.uEps ε
    let X := bncCornerSigma q Λ uIn εa εb ε
    let rS := toNullField X.1
    let ωS := toNullField X.2.1
    let φS := toNullField X.2.2
    ∃ R W F : ℝ × ℝ → ℝ,
    let K := bnc04Domain (c-δ) c (c+δ)
    IsDoubleNullSolution 3 Λ K (fun p => Real.exp (W p)) R F ∧
    ContDiffOn ℝ 3 W K ∧
    Inv.fieldCkNorm 3 (bncQuadrant c δ) F+Inv.fieldCkNorm 3 (bncQuadrant c δ) W+
      Inv.fieldCkNorm 4 (bncQuadrant c δ) R ≤ C ∧
    (∀ wp ww wr : List Bool, wp.length=3 → ww.length=3 → wr.length=4 →
      ∀ p ∈ bncQuadrant c δ, |wordPartial K wp F p|+|wordPartial K ww W p|+
        |wordPartial K wr R p| ≤ C) ∧
    EqOn R rS (centreTriangle (c-δ) c) ∧ EqOn W ωS (centreTriangle (c-δ) c) ∧
    EqOn F φS (centreTriangle (c-δ) c) ∧
    (∀ v ∈ Icc c (c+δ), R (c,v)=rC ε (v-c) ∧ W (c,v)=ωC ε (v-c) ∧ F (c,v)=φC ε (v-c)) ∧
    (∀ t ∈ Icc (c-δ) c, R (t,t)=0 ∧ partialV K R (t,t)=1/2 ∧
      W (t,t)=0 ∧ F (t,t)=bncCentreDatum q ε t) ∧
    (∀ p ∈ K, p.1 < p.2 → 0 < R p) ∧
    ∀ r' ω' φ' : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (centreTriangle (c-δ) c) (fun p => Real.exp (ω' p)) r' φ' →
      (∀ p ∈ centreTriangle (c-δ) c, p.1 < p.2 → 0 < r' p) →
      (∀ t ∈ Icc (c-δ) c, r' (t,t)=0 ∧ partialV (centreTriangle (c-δ) c) r' (t,t)=1/2 ∧
        ω' (t,t)=0 ∧ φ' (t,t)=bncCentreDatum q ε t) →
      bnc09QuadrantClass Λ c δ r' ω' φ' →
      (∀ v ∈ Icc c (c+δ), r' (c,v)=rC ε (v-c) ∧ ω' (c,v)=ωC ε (v-c) ∧ φ' (c,v)=φC ε (v-c)) →
      ∀ p ∈ K, r' p=R p ∧ ω' p=W p ∧ φ' p=F p := by
  classical
  obtain ⟨δ,hδ,hδH,hM⟩ := bnc09RpLoc_mixed_construction_from_approximants
    hq hΛ hab hJ huIn huIn1 hC hH hH0
  refine ⟨δ,hδ,hδH,?_⟩
  intro rC ωC φC cr cw cp family
  choose n₀ X spec using fun ε : Icc εa εb => family ε.val ε.property
  let n0T := fun ε => if hε : ε ∈ Icc εa εb then n₀ ⟨ε,hε⟩ else 0
  let XA := fun ε => if hε : ε ∈ Icc εa εb then X ⟨ε,hε⟩ else fun _ _ => (0,0,0)
  apply hM n0T (fun ε n p => (XA ε n p).1) (fun ε n p => (XA ε n p).2.1)
    (fun ε n p => (XA ε n p).2.2) rC ωC φC
  · intro ε hε n hn
    have hn' : n₀ ⟨ε,hε⟩ ≤ n := by simpa only [n0T,dite_eq_left hε] using hn
    simpa only [XA,dite_eq_left hε] using ((spec ⟨ε,hε⟩).1 n hn').1
  · intro ε hε n hn
    have hn' : n₀ ⟨ε,hε⟩ ≤ n := by simpa only [n0T,dite_eq_left hε] using hn
    simpa only [XA,dite_eq_left hε] using ((spec ⟨ε,hε⟩).1 n hn').2.1
  · intro ε hε n hn
    have hn' : n₀ ⟨ε,hε⟩ ≤ n := by simpa only [n0T,dite_eq_left hε] using hn
    obtain ⟨ρ,hρ,hρH,hb⟩ := ((spec ⟨ε,hε⟩).1 n hn').2.2
    refine ⟨ρ,hρ,hρH,?_,?_,?_⟩
    · intro p hp
      simpa only [XA,dite_eq_left hε] using congrArg Prod.fst (hb hp)
    · intro p hp
      simpa only [XA,dite_eq_left hε] using congrArg (fun t => t.2.1) (hb hp)
    · intro p hp
      simpa only [XA,dite_eq_left hε] using congrArg (fun t => t.2.2) (hb hp)
  · exact cr
  · exact cw
  · exact cp
  · intro ε hε
    simpa only [XA,dite_eq_left hε] using (spec ⟨ε,hε⟩).2

end CriticalCollapse.BnChainA
