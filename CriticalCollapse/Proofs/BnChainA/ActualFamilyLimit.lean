module

public import CriticalCollapse.Proofs.BnChainA.CanonicalLimit
public import CriticalCollapse.Proofs.BnChainC.CornerClass

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology GtCt14 Loc4Thm171 Bnc04b Bnc04c Bnc04d Bnc04e Bnc181 B03265 Gcc258 Loc4 CentreExt SmallSet2.Unique GGGou2

/-- Graph node BNC09-Rp-LOC#limit-c3, actual family application
. All actual tensor, system, data, operator,
forcing, row-integral, third-source and radius-ratio limits are stated
directly, with the original bound, inverse identities, corner continuity
and seam regularity. The common width precedes the actual family. -/
theorem bnc09RpLoc_limit_actual_families
    {q Λ uIn εa εb ε₂ εStar C H : ℝ} {P : ℝ → Prop}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (Elem.eps1 uIn) ε₂ εStar P))
    (huIn : uIn < 0) (huIn1 : |uIn| < 1) (hC : 0 ≤ C) (hH : 0 < H)
    (hH0 : H ≤ bncCornerEta0 q Λ uIn εa εb) :
    ∃ (δ : ℝ) (hδ : 0 < δ), δ ≤ H ∧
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
    ∃ (n₀ : ℝ → ℕ) (rA ωA φA : ℝ → ℕ → ℝ × ℝ → ℝ),
    ∀ ε ∈ Icc εa εb,
    let c := Elem.uEps ε
    let X := bncCornerSigma q Λ uIn εa εb ε
    let rS := toNullField X.1
    let ωS := toNullField X.2.1
    let φS := toNullField X.2.2
    let rn := fun n => rA ε (n+n₀ ε)
    let ωn := fun n => ωA ε (n+n₀ ε)
    let φn := fun n => φA ε (n+n₀ ε)
    ∃ (hn : ∀ n, IsDoubleNullSolution 3 Λ (bncQuadrant c δ)
      (fun p => Real.exp (ωn n p)) (rn n) (φn n))
      (gn : ∀ n, CornerGeometry c δ (rn n) ((1-(27/1000:ℝ))/2) ((1+(27/1000:ℝ))/2)),
    ∃ (σ : ℕ → ℕ) (r ω φ : ℝ × ℝ → ℝ), StrictMono σ ∧
      IsDoubleNullSolution 3 Λ (bncQuadrant c δ) (fun p => Real.exp (ω p)) r φ ∧
      ContDiffOn ℝ 3 ω (bncQuadrant c δ) ∧
      UniformJetLimit 4 (bncQuadrant c δ) (fun n => rn (σ n)) r ∧
      UniformJetLimit 3 (bncQuadrant c δ) (fun n => ωn (σ n)) ω ∧
      UniformJetLimit 3 (bncQuadrant c δ) (fun n => φn (σ n)) φ ∧
      (∀ u ∈ Icc (c-δ) c, r (u,c)=rS (u,c) ∧ ω (u,c)=ωS (u,c) ∧ φ (u,c)=φS (u,c)) ∧
      (∀ y ∈ Icc 0 δ, r (c,c+y)=rC ε y ∧ ω (c,c+y)=ωC ε y ∧ φ (c,c+y)=φC ε y) ∧
      (∀ p ∈ bncQuadrant c δ, (p.2-p.1)/4 ≤ r p) ∧
      Inv.fieldCkNorm 3 (bncQuadrant c δ) φ+Inv.fieldCkNorm 3 (bncQuadrant c δ) ω+
        Inv.fieldCkNorm 4 (bncQuadrant c δ) r ≤ C ∧
      ContDiffOn ℝ 4 (fun p => if p.2 ≤ c then rS p else r p)
        (centreTriangle (c-δ) c ∪ bncQuadrant c δ) ∧
      ContDiffOn ℝ 3 (fun p => if p.2 ≤ c then ωS p else ω p)
        (centreTriangle (c-δ) c ∪ bncQuadrant c δ) ∧
      ContDiffOn ℝ 3 (fun p => if p.2 ≤ c then φS p else φ p)
        (centreTriangle (c-δ) c ∪ bncQuadrant c δ) ∧
      ∃ (g : CornerGeometry c δ r ((1-(27/1000:ℝ))/2) ((1+(27/1000:ℝ))/2))
        (hφ : ContDiffOn ℝ 3 φ (bncQuadrant c δ)),
      Tendsto (fun n => borelCornerOperator hδ (gn (σ n))) atTop (𝓝 (borelCornerOperator hδ g)) ∧
      (∀ (vertical : Bool) (q : ℝ) (hq : 0 < q),
        Tendsto (fun n => borelSourceRow hδ (gn (σ n)) vertical hq) atTop
          (𝓝 (borelSourceRow hδ g vertical hq))) ∧
      TendstoUniformlyOn (fun n => thirdSource02 (bncQuadrant c δ) (rn (σ n)) (φn (σ n)))
        (thirdSource02 (bncQuadrant c δ) r φ) atTop (bncQuadrant c δ) ∧
      TendstoUniformlyOn (fun n => thirdSource11 (bncQuadrant c δ) (rn (σ n)) (φn (σ n)))
        (thirdSource11 (bncQuadrant c δ) r φ) atTop (bncQuadrant c δ) ∧
      TendstoUniformlyOn (fun n => thirdSource20 (bncQuadrant c δ) (rn (σ n)) (φn (σ n)))
        (thirdSource20 (bncQuadrant c δ) r φ) atTop (bncQuadrant c δ) ∧
      Tendsto (fun n => actualBorelCornerForcing hδ (gn (σ n)) (hn (σ n)).2.2.2.2.1) atTop
        (𝓝 (actualBorelCornerForcing hδ g hφ)) ∧
      Tendsto (fun n => actualBorelJet hδ (hn (σ n)).2.2.2.2.1) atTop (𝓝 (actualBorelJet hδ hφ)) ∧
      Tendsto (fun n => actualBorelEdges hδ (hn (σ n)).2.2.2.2.1) atTop (𝓝 (actualBorelEdges hδ hφ)) ∧
      TendstoUniformlyOn (fun n p => rn (σ n) p/r p) (fun _ => 1) atTop
        (bncPuncturedQuadrant c δ) ∧
      (∀ n, actualBorelJet hδ (hn (σ n)).2.2.2.2.1 =
        Ring.inverse (1-borelCornerOperator hδ (gn (σ n)))
          (actualBorelCornerForcing hδ (gn (σ n)) (hn (σ n)).2.2.2.2.1)) ∧
      actualBorelJet hδ hφ = Ring.inverse (1-borelCornerOperator hδ g)
        (actualBorelCornerForcing hδ g hφ) ∧
      UniformJetCauchy 3 (bncQuadrant c δ) (fun n => φn (σ n)) ∧
      ContinuousOn (transportJets (bncQuadrant c δ) φ).1 (bncQuadrant c δ) ∧
      ContinuousOn (transportJets (bncQuadrant c δ) φ).2.1 (bncQuadrant c δ) ∧
      ContinuousOn (transportJets (bncQuadrant c δ) φ).2.2.1 (bncQuadrant c δ) ∧
      ContinuousOn (transportJets (bncQuadrant c δ) φ).2.2.2 (bncQuadrant c δ) := by
  classical
  obtain ⟨δ,hδ,hδH,hM⟩ := bnc09RpLoc_canonical_limit_from_approximants
    hq hΛ hab hJ huIn huIn1 hC hH hH0
  refine ⟨δ,hδ,hδH,?_⟩
  intro rC ωC φC cr cw cp family
  choose n₀ X spec using fun ε : Icc εa εb => family ε.val ε.property
  let n0T := fun ε => if hε : ε ∈ Icc εa εb then n₀ ⟨ε,hε⟩ else 0
  let XA := fun ε => if hε : ε ∈ Icc εa εb then X ⟨ε,hε⟩ else fun _ _ => (0,0,0)
  refine ⟨n0T,(fun ε n p => (XA ε n p).1),(fun ε n p => (XA ε n p).2.1),
    (fun ε n p => (XA ε n p).2.2),?_⟩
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
