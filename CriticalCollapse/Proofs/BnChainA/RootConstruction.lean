module

public import CriticalCollapse.Proofs.BnChainA.ApproximationMarching
public import CriticalCollapse.Proofs.BnChainA.ApproximantRestriction
public import CriticalCollapse.Proofs.BnChainA.ActualFamilyAssembly
public import CriticalCollapse.Proofs.BnChainA.ApproximationChoices

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology YClass Bnc04b Bnc181 B03265 Gcc258 Loc4 CentreExt SmallSet2.Unique GGGou2

/-- Graph node BNC09-Rp-LOC: constructs the
actual cutoff data, finite GT-10 march, uniform C3/C4 bound, canonical
limit and mixed-domain solution with the full source uniqueness clause.
All widths and C are chosen before epsilon and the cone family. The
complete BN-06 conclusion is the only unresolved named predecessor;
no approximant solution or estimate is assumed. -/
theorem bnc09RpLoc_of_inputs
    {KC Λ q uIn εa εb ε₂ εStar : ℝ} {P : ℝ → Prop}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (Elem.eps1 uIn) ε₂ εStar P))
    (huIn : uIn < 0) (huIn1 : |uIn| < 1) (hKC : 0 ≤ KC) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ H : ℝ, 0 < H ∧
      H ≤ bncCornerEta0 q Λ uIn εa εb ∧ H ≤ 1/(8*(KC+1)) ∧
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ H ∧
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
  obtain ⟨C,hC,H,hH,hH0,hwidth,η3,hη3,hη3H,hApprox⟩ :=
    bnc09RpLoc_approximation_marching_of_inputs hq hΛ hab hJ huIn huIn1 hKC
  obtain ⟨δ,hδ,hδη3,hAssembly⟩ := bnc09RpLoc_assemble_actual_families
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
