module

public import CriticalCollapse.Proofs.BnChainA.CanonicalLimit
public import CriticalCollapse.Proofs.BnChainA.ReferenceSolution
public import CriticalCollapse.Proofs.BnChainA.MixedAssembly

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology GtCt14 Loc4Thm171 CentreExt Bnc04b Bnc04c Bnc04d Bnc04e
open B03265 Gcc258 SmallSet2.Unique GGGou2 Bnc181

/-- Graph node BNC09-Rp-LOC, complete canonical analytic construction
. The actual supplied approximants and
prescribed cone convergence construct a solution with every root clause,
including uniqueness, on a common width fixed before epsilon and n0.
The full system, reference agreement, regular centre, original norm and
whole-domain top-jet bounds are stated directly. The remaining graph
application is the construction of these actual approximants by marching,
with its entire strip/gluing/progress statement; no fragment of that
predecessor is represented as a completed graph hypothesis here. -/
theorem bnc09RpLoc_mixed_construction_from_approximants
    {q Λ uIn εa εb ε₂ εStar C H : ℝ} {P : ℝ → Prop}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (Elem.eps1 uIn) ε₂ εStar P))
    (huIn : uIn < 0) (huIn1 : |uIn| < 1) (hC : 0 ≤ C) (hH : 0 < H)
    (hH0 : H ≤ bncCornerEta0 q Λ uIn εa εb) :
    ∃ (δ : ℝ) (_hδ : 0 < δ), δ ≤ H ∧
    ∀ (n₀ : ℝ → ℕ) (rA ωA φA : ℝ → ℕ → ℝ × ℝ → ℝ)
      (rC ωC φC : ℝ → ℝ → ℝ),
    (∀ ε ∈ Icc εa εb, ∀ n ≥ n₀ ε,
      IsDoubleNullSolution 3 Λ (bncQuadrant (Elem.uEps ε) H)
        (fun p => Real.exp (ωA ε n p)) (rA ε n) (φA ε n)) →
    (∀ ε ∈ Icc εa εb, ∀ n ≥ n₀ ε,
      Inv.fieldCkNorm 3 (bncQuadrant (Elem.uEps ε) H) (φA ε n)+
        Inv.fieldCkNorm 3 (bncQuadrant (Elem.uEps ε) H) (ωA ε n)+
        Inv.fieldCkNorm 4 (bncQuadrant (Elem.uEps ε) H) (rA ε n) ≤ C) →
    (∀ ε ∈ Icc εa εb, ∀ n ≥ n₀ ε,
      let c := Elem.uEps ε
      let X := bncCornerSigma q Λ uIn εa εb ε
      ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ H ∧
        EqOn (rA ε n) (toNullField X.1) (Icc (c-H) c ×ˢ Icc c (c+ρ)) ∧
        EqOn (ωA ε n) (toNullField X.2.1) (Icc (c-H) c ×ˢ Icc c (c+ρ)) ∧
        EqOn (φA ε n) (toNullField X.2.2) (Icc (c-H) c ×ˢ Icc c (c+ρ))) →
    (∀ ε ∈ Icc εa εb, ContDiffOn ℝ 4 (rC ε) (Icc 0 H)) →
    (∀ ε ∈ Icc εa εb, ContDiffOn ℝ 3 (ωC ε) (Icc 0 H)) →
    (∀ ε ∈ Icc εa εb, ContDiffOn ℝ 3 (φC ε) (Icc 0 H)) →
    (∀ ε ∈ Icc εa εb, Tendsto (fun n =>
      YClass.ckNorm 3 H ((fun y => φA ε n (Elem.uEps ε,Elem.uEps ε+y))-φC ε)+
      YClass.ckNorm 4 H ((fun y => rA ε n (Elem.uEps ε,Elem.uEps ε+y))-rC ε)+
      YClass.ckNorm 3 H ((fun y => ωA ε n (Elem.uEps ε,Elem.uEps ε+y))-ωC ε)) atTop (𝓝 0)) →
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
  obtain ⟨δ,hδ,hδH,hlim⟩ := bnc09RpLoc_canonical_limit_from_approximants
    hq hΛ hab hJ huIn huIn1 hC hH hH0
  refine ⟨δ,hδ,hδH,?_⟩
  intro n₀ rA ωA φA rC ωC φC hs hb hbase hrC hwC hpC hcone ε hε c X rS ωS φS
  obtain ⟨hn,gn,σ,r,ω,φ,hσ,hsol,hw3,lr,lw,lp,ed,cd,lo,nb,pr,pw,pp,_⟩ :=
    hlim n₀ rA ωA φA rC ωC φC hs hb hbase hrC hwC hpC hcone ε hε
  obtain ⟨ref,cen,pos⟩ := bnc09RpLoc_reference_solution hq hΛ hab hJ huIn huIn1 hε
  have data : ∀ v ∈ Icc c (c+δ), r (c,v)=rC ε (v-c) ∧
      ω (c,v)=ωC ε (v-c) ∧ φ (c,v)=φC ε (v-c) := by
    intro v hv
    have he := cd (v-c) ⟨by linarith [hv.1],by linarith [hv.2]⟩
    change r (c,c+(v-c))=rC ε (v-c) ∧ ω (c,c+(v-c))=ωC ε (v-c) ∧
      φ (c,c+(v-c))=φC ε (v-c) at he
    rwa [show c+(v-c)=v by ring] at he
  refine ⟨(fun p => if p.2 ≤ c then rS p else r p),
    (fun p => if p.2 ≤ c then ωS p else ω p),
    (fun p => if p.2 ≤ c then φS p else φ p),?_⟩
  exact bnc09RpLoc_assemble_mixed_solution hδ (hδH.trans hH0) hΛ
    ref cen pos hsol lo ed data nb pr pw pp

end CriticalCollapse.BnChainA
