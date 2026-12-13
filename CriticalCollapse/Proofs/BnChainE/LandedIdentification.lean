module

public import CriticalCollapse.Proofs.BnChainA.LandedSourceFamilies

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology YClass GtCt14 Loc4Thm171 Bnc04b Bnc04c Bnc04d Bnc04e Bnc181
open B03265 Gcc258 Loc4 CentreExt SmallSet2.Unique GGGou2 B0 B0x287 Elem B0ChainB
open BnChainA

/-- Graph node BNC09-Rp-ID/route-rloc-class.
The landed complete R-prime-LOC construction identifies every competitor
in precisely its source uniqueness class. The background, common width,
common top-jet bound, left agreement and cone data are constructed by the
landed export. No R-prime-LOC hypothesis remains. The comparison's centre
and top data are the source boundary data, and its regularity is only C2
on the left and the one-sided quadrant class. Width and bound precede all
epsilon and comparison fields. The three conclusions are equality on the
entire closed corner polygon, including the corner and the joining edge. -/
theorem bnc09RpId_routeRlocClass_landed (N : ℕ) (hn : 4 ≤ N) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∃ Ω2 r φ : ℝ × ℝ → ℝ,
    (IsDoubleNullSolution 3 Λ (b0P N uIn V0) Ω2 r φ ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse N Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV N p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV N p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0, r (u,b0VGamma N u)=0 ∧
        hawkingMass Λ (b0P N uIn V0) Ω2 r (u,b0VGamma N u)=0 ∧
        φ (u,b0VGamma N u)=-b0c N*Real.log (-u) ∧
        partialV (b0P N uIn V0) r (u,b0VGamma N u)/
          (2*(N:ℝ)*|b0VGamma N u|^(2*(N:ℝ)-1))=1/2) ∧
    ∀ {KC εa εb ε₂ εStar : ℝ} {P : ℝ → Prop},
    εa ≤ εb →
    Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 uIn) ε₂ εStar P) → 0 ≤ KC →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ H : ℝ, 0 < H ∧
      H ≤ bncCornerEta0 (b0c N) Λ uIn εa εb ∧ H ≤ 1/(8*(KC+1)) ∧
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ H ∧
    ∀ (rC ωC φC : ℝ → ℝ → ℝ)
      (_hrC : ∀ ε ∈ Icc εa εb, ContDiffOn ℝ 4 (rC ε) (Icc 0 H))
      (_hωC : ∀ ε ∈ Icc εa εb, ContDiffOn ℝ 3 (ωC ε) (Icc 0 H))
      (_hφC : ∀ ε ∈ Icc εa εb, ContDiffOn ℝ 3 (φC ε) (Icc 0 H))
      (_hωC0 : ∀ ε ∈ Icc εa εb, ωC ε 0=0)
      (_hrC0 : ∀ ε ∈ Icc εa εb, derivWithin (rC ε) (Icc 0 H) 0=1/2)
      (_hK : ∀ ε ∈ Icc εa εb, ckNorm 3 H (φC ε)+ckNorm 3 H (ωC ε)+ckNorm 4 H (rC ε) ≤ KC)
    (_hrData : ∀ ε ∈ Icc εa εb, ∀ y ∈ Icc 0 H,
      rC ε y=r (toUV N (uEps ε,uEps ε+y)))
    (_hφData : ∀ ε ∈ Icc εa εb, ∀ y ∈ Icc 0 H,
      φC ε y=(1-ε)*φ (toUV N (uEps ε,uEps ε+y)))
    (_hRayC : ∀ ε ∈ Icc εa εb, ∀ y ∈ Icc 0 H,
      derivWithin (ωC ε) (Icc 0 H) y*derivWithin (rC ε) (Icc 0 H) y =
      derivWithin (derivWithin (rC ε) (Icc 0 H)) (Icc 0 H) y+
        rC ε y*(derivWithin (φC ε) (Icc 0 H) y*derivWithin (φC ε) (Icc 0 H) y))
    ,
    ∀ ε ∈ Icc εa εb,
    let c := Elem.uEps ε
    let X := bncCornerSigma (b0c N) Λ uIn εa εb ε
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
      W (t,t)=0 ∧ F (t,t)=bncCentreDatum (b0c N) ε t) ∧
    (∀ p ∈ K, p.1 < p.2 → 0 < R p) ∧
    ∀ r' ω' φ' : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (centreTriangle (c-δ) c) (fun p => Real.exp (ω' p)) r' φ' →
      (∀ p ∈ centreTriangle (c-δ) c, p.1 < p.2 → 0 < r' p) →
      (∀ t ∈ Icc (c-δ) c, r' (t,t)=0 ∧ partialV (centreTriangle (c-δ) c) r' (t,t)=1/2 ∧
        ω' (t,t)=0 ∧ φ' (t,t)=bncCentreDatum (b0c N) ε t) →
      bnc09QuadrantClass Λ c δ r' ω' φ' →
      (∀ v ∈ Icc c (c+δ), r' (c,v)=rC ε (v-c) ∧ ω' (c,v)=ωC ε (v-c) ∧ φ' (c,v)=φC ε (v-c)) →
      EqOn r' R K ∧ EqOn ω' W K ∧ EqOn φ' F K := by
  obtain ⟨U,Vstar,hU,hVstar,provide⟩ :=
    BnChainA.bnc09RpLoc_from_landed_solution N hn Λ hΛ
  refine ⟨U,Vstar,hU,hVstar,?_⟩
  intro uIn V0 hu huIn hV0 hVstar
  obtain ⟨Ω2,r,φ,hbg,corner⟩ := provide uIn V0 hu huIn hV0 hVstar
  refine ⟨Ω2,r,φ,hbg,?_⟩
  intro KC εa εb ε₂ εStar P hab hJ hKC
  obtain ⟨C,hC,H,hH,hH0,hwidth,δ,hδ,hδH,solve⟩ := corner hab hJ hKC
  refine ⟨C,hC,H,hH,hH0,hwidth,δ,hδ,hδH,?_⟩
  intro rC ωC φC hrC hωC hφC hωC0 hrC0 hK hrData hφData hRayC ε hε
  obtain ⟨R,W,F,hs,hW,hbound,hjets,hR,hω,hφ,hcone,hcentre,hpos,unique⟩ :=
    solve rC ωC φC hrC hωC hφC hωC0 hrC0 hK hrData hφData hRayC ε hε
  refine ⟨R,W,F,hs,hW,hbound,hjets,hR,hω,hφ,hcone,hcentre,hpos,?_⟩
  intro r' ω' φ' hs' hpos' hcentre' hclass' hcone'
  have he := unique r' ω' φ' hs' hpos' hcentre' hclass' hcone'
  exact ⟨fun p hp => (he p hp).1,
    fun p hp => (he p hp).2.1,fun p hp => (he p hp).2.2⟩

end CriticalCollapse.BnChainE
