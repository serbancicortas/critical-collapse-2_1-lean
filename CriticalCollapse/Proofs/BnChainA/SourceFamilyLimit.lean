module

public import CriticalCollapse.Proofs.BnChainA.ApproximationMarching
public import CriticalCollapse.Proofs.BnChainA.ApproximantRestriction
public import CriticalCollapse.Proofs.BnChainA.ActualFamilyLimit
public import CriticalCollapse.Proofs.BnChainA.ApproximationChoices

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology YClass GtCt14 Loc4Thm171 Bnc04b Bnc04c Bnc04d Bnc04e Bnc181 B03265 Gcc258 Loc4 CentreExt SmallSet2.Unique GGGou2

/-- Graph node BNC09-Rp-LOC#limit-c3:
the actual cutoff family and finite march supply the complete literal
limit construction. No approximant solution, norm, base agreement or
convergence is assumed. The only unresolved named predecessor is the
complete four-clause BN-06 conclusion. -/
theorem bnc09RpLoc_limit_of_inputs
    {KC Λ q uIn εa εb ε₂ εStar : ℝ} {P : ℝ → Prop}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (Elem.eps1 uIn) ε₂ εStar P))
    (huIn : uIn < 0) (huIn1 : |uIn| < 1) (hKC : 0 ≤ KC) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ H : ℝ, 0 < H ∧
      H ≤ bncCornerEta0 q Λ uIn εa εb ∧ H ≤ 1/(8*(KC+1)) ∧
    ∃ (δ : ℝ) (hδ : 0 < δ), δ ≤ H ∧
    ∀ (rC ωC φC : ℝ → ℝ → ℝ)
      (hrC : ∀ ε ∈ Icc εa εb, ContDiffOn ℝ 4 (rC ε) (Icc 0 H))
      (hωC : ∀ ε ∈ Icc εa εb, ContDiffOn ℝ 3 (ωC ε) (Icc 0 H))
      (hφC : ∀ ε ∈ Icc εa εb, ContDiffOn ℝ 3 (φC ε) (Icc 0 H))
      (hωC0 : ∀ ε ∈ Icc εa εb, ωC ε 0=0)
      (hrC0 : ∀ ε ∈ Icc εa εb, derivWithin (rC ε) (Icc 0 H) 0=1/2)
      (hK : ∀ ε ∈ Icc εa εb, ckNorm 3 H (φC ε)+ckNorm 3 H (ωC ε)+ckNorm 4 H (rC ε) ≤ KC)
    (hBn06 : ∀ ε ∈ Icc εa εb,
      let c := Elem.uEps ε
      let X := bncCornerSigma q Λ uIn εa εb ε
      let φS := fun y => toNullField X.2.2 (c,c+y)
      let rS := fun y => toNullField X.1 (c,c+y)
      let ωS := fun y => toNullField X.2.1 (c,c+y)
      (∀ j ≤ 5, iteratedDerivWithin j (φC ε) (Icc 0 H) 0 = iteratedDerivWithin j φS (Icc 0 H) 0) ∧
      (∀ j ≤ 4, iteratedDerivWithin j (rC ε) (Icc 0 H) 0 = iteratedDerivWithin j rS (Icc 0 H) 0) ∧
      (∀ j ≤ 3, iteratedDerivWithin j (ωC ε) (Icc 0 H) 0 = iteratedDerivWithin j ωS (Icc 0 H) 0) ∧
      (iteratedDerivWithin 5 (rC ε) (Icc 0 H) 0-iteratedDerivWithin 5 rS (Icc 0 H) 0 =
        (3*|Λ|/16)*ε*(2-ε)*q^2/c^2 ∧
        iteratedDerivWithin 5 (rC ε) (Icc 0 H) 0 ≠ iteratedDerivWithin 5 rS (Icc 0 H) 0))
    (hRayC : ∀ ε ∈ Icc εa εb, ∀ y ∈ Icc 0 H,
      derivWithin (ωC ε) (Icc 0 H) y*derivWithin (rC ε) (Icc 0 H) y =
      derivWithin (derivWithin (rC ε) (Icc 0 H)) (Icc 0 H) y+
        rC ε y*(derivWithin (φC ε) (Icc 0 H) y*derivWithin (φC ε) (Icc 0 H) y))
    ,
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
  obtain ⟨C,hC,H,hH,hH0,hwidth,η3,hη3,hη3H,hApprox⟩ :=
    bnc09RpLoc_approximation_marching_of_inputs hq hΛ hab hJ huIn huIn1 hKC
  obtain ⟨δ,hδ,hδη3,hAssembly⟩ := bnc09RpLoc_limit_actual_families
    hq hΛ hab hJ huIn huIn1 hC hη3 (hη3H.trans hH0)
  refine ⟨C,hC,H,hH,hH0,hwidth,δ,hδ,hδη3.trans hη3H,?_⟩
  intro rC ωC φC hrC hωC hφC hωC0 hrC0 hK hBn06 hRayC
  obtain ⟨χ,hχ,hχnear,hχfar⟩ := bnc09RpLoc_cutoff_choice
  obtain ⟨ρ,hρ,hρH,hρmono,hρlim⟩ := bnc09RpLoc_scale_choice hH
  have sub : Icc (0:ℝ) η3 ⊆ Icc 0 H := fun y hy => ⟨hy.1,hy.2.trans hη3H⟩
  apply hAssembly rC ωC φC
    (fun ε hε => (hrC ε hε).mono sub)
    (fun ε hε => (hωC ε hε).mono sub)
    (fun ε hε => (hφC ε hε).mono sub)
  intro ε hε c S S'
  obtain ⟨n₀,X,spec,convergence⟩ := hApprox ε hε hχ hχnear hχfar
    (hφC ε hε) (hrC ε hε) (hωC ε hε) (hωC0 ε hε) (hrC0 ε hε)
    (hK ε hε) (hBn06 ε hε) (hRayC ε hε) hρ hρH hρmono hρlim
  have hs (n : ℕ) (hn : n₀ ≤ n) := (spec n hn).1
  have hb : ∀ n ≥ n₀, ∃ ρ', 0 < ρ' ∧ ρ' ≤ H ∧
      EqOn (X n) S' (Icc (c-H) c ×ˢ Icc c (c+ρ')) := by
    intro n hn
    refine ⟨ρ n,hρ n,by linarith [hρH n],?_⟩
    intro p hp
    have he := (spec n hn).2.1 p hp
    exact Prod.ext he.1 (Prod.ext he.2.1 he.2.2)
  obtain ⟨hsη,hbη,hlη⟩ := bnc09RpLoc_approximants_restrict (X := X) (S := S')
    hη3 hη3H hs hb (hrC ε hε) (hωC ε hε) (hφC ε hε) convergence
  refine ⟨n₀,X,?_,hlη⟩
  intro n hn
  exact ⟨hsη n hn,(spec n hn).2.2.2,hbη n hn⟩

end CriticalCollapse.BnChainA
