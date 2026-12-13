module

public import CriticalCollapse.Proofs.BnChainA.CanonicalSourceJets
public import CriticalCollapse.Proofs.BnChainA.SourceFamilyLimit
public import CriticalCollapse.Proofs.BnChainA.RootConstruction

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology YClass GtCt14 Loc4Thm171 Bnc04b Bnc04c Bnc04d Bnc04e Bnc181
open B03265 Gcc258 Loc4 CentreExt SmallSet2.Unique GGGou2 B0 B0x287 Elem B0ChainB

/-- Graph node BNC09-Rp-LOC#limit-c3: the actual source
cone family and the landed global background yield the complete node
conclusion. All FOUR BN-06 clauses for the exact canonical Sigma are
proved internally; no named predecessor or approximant estimate is assumed.
All common widths and constants precede epsilon and the cone family. -/
theorem bnc09RpLoc_limit_from_landed_solution (N : ℕ) (hn : 4 ≤ N) (Λ : ℝ) (hΛ : Λ < 0) :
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
    ∃ (δ : ℝ) (hδ : 0 < δ), δ ≤ H ∧
    ∀ (rC ωC φC : ℝ → ℝ → ℝ)
      (hrC : ∀ ε ∈ Icc εa εb, ContDiffOn ℝ 4 (rC ε) (Icc 0 H))
      (hωC : ∀ ε ∈ Icc εa εb, ContDiffOn ℝ 3 (ωC ε) (Icc 0 H))
      (hφC : ∀ ε ∈ Icc εa εb, ContDiffOn ℝ 3 (φC ε) (Icc 0 H))
      (hωC0 : ∀ ε ∈ Icc εa εb, ωC ε 0=0)
      (hrC0 : ∀ ε ∈ Icc εa εb, derivWithin (rC ε) (Icc 0 H) 0=1/2)
      (hK : ∀ ε ∈ Icc εa εb, ckNorm 3 H (φC ε)+ckNorm 3 H (ωC ε)+ckNorm 4 H (rC ε) ≤ KC)
    (hrData : ∀ ε ∈ Icc εa εb, ∀ y ∈ Icc 0 H,
      rC ε y=r (toUV N (uEps ε,uEps ε+y)))
    (hφData : ∀ ε ∈ Icc εa εb, ∀ y ∈ Icc 0 H,
      φC ε y=(1-ε)*φ (toUV N (uEps ε,uEps ε+y)))
    (hRayC : ∀ ε ∈ Icc εa εb, ∀ y ∈ Icc 0 H,
      derivWithin (ωC ε) (Icc 0 H) y*derivWithin (rC ε) (Icc 0 H) y =
      derivWithin (derivWithin (rC ε) (Icc 0 H)) (Icc 0 H) y+
        rC ε y*(derivWithin (φC ε) (Icc 0 H) y*derivWithin (φC ε) (Icc 0 H) y))
    ,
    ∃ (n₀ : ℝ → ℕ) (rA ωA φA : ℝ → ℕ → ℝ × ℝ → ℝ),
    ∀ ε ∈ Icc εa εb,
    let c := Elem.uEps ε
    let X := bncCornerSigma (b0c N) Λ uIn εa εb ε
    let rS := toNullField X.1
    let ωS := toNullField X.2.1
    let φS := toNullField X.2.2
    let rn := fun n => rA ε (n+n₀ ε)
    let ωn := fun n => ωA ε (n+n₀ ε)
    let φn := fun n => φA ε (n+n₀ ε)
    ∃ (hn : ∀ n, IsDoubleNullSolution 3 Λ (bncQuadrant c δ)
      (fun p => Real.exp (ωn n p)) (rn n) (φn n))
      (gn : ∀ n, CornerGeometry c δ (rn n) ((1-(27/1000:ℝ))/2) ((1+(27/1000:ℝ))/2)),
    ∃ (σ : ℕ → ℕ) (r : ℝ × ℝ → ℝ) (ω : ℝ × ℝ → ℝ) (φ : ℝ × ℝ → ℝ), StrictMono σ ∧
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
      (∀ (vertical : Bool) (qRow : ℝ) (hq : 0 < qRow),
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
  obtain ⟨U,Vstar,C_I,C_H,hU,hVstar,hCI,hCH,produce⟩ :=
    B0ChainANinth.b0Sol_source N hn Λ hΛ
  refine ⟨min U (1/2),Vstar,lt_min hU (by norm_num),hVstar,?_⟩
  intro uIn V0 hu huIn hV0 hVstar
  obtain ⟨ΩI,rI,φI,ΩV,rV,φV,h31,h41,Ω2,r,φ,hs⟩ :=
    produce uIn V0 (hu.trans (min_le_left _ _)) huIn hV0 hVstar
  refine ⟨Ω2,r,φ,hs,?_⟩
  intro KC εa εb ε₂ εStar P hab hJ hKC
  have huIn1 : |uIn| < 1 := (hu.trans (min_le_right _ _)).trans_lt (by norm_num)
  obtain ⟨C,hC,H,hH,hH0,hwidth,δ,hδ,hδH,assemble⟩ := bnc09RpLoc_limit_of_inputs
    (b0Par_c_pos N hn).le hΛ hab hJ huIn huIn1 hKC
  refine ⟨C,hC,H,hH,hH0,hwidth,δ,hδ,hδH,?_⟩
  intro rC ωC φC hrC hωC hφC hωC0 hrC0 hK hrData hφData hRayC
  apply assemble rC ωC φC hrC hωC hφC hωC0 hrC0 hK
  · intro ε hε
    exact bn06_canonical_cone_jets hn hΛ hab hJ huIn huIn1 hV0 hε hH hH0
      hs (hrData ε hε) (hφData ε hε) (hωC ε hε) (hωC0 ε hε) (by
        simpa only [show (2:ℕ)=1+1 from rfl, iteratedDerivWithin_succ,
          iteratedDerivWithin_one,iteratedDerivWithin_zero] using hRayC ε hε)
  · exact hRayC

/-- Graph node BNC09-Rp-LOC: the actual source
cone family and the landed global background yield the complete node
conclusion. All FOUR BN-06 clauses for the exact canonical Sigma are
proved internally; no named predecessor or approximant estimate is assumed.
All common widths and constants precede epsilon and the cone family. -/
theorem bnc09RpLoc_from_landed_solution (N : ℕ) (hn : 4 ≤ N) (Λ : ℝ) (hΛ : Λ < 0) :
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
      (hrC : ∀ ε ∈ Icc εa εb, ContDiffOn ℝ 4 (rC ε) (Icc 0 H))
      (hωC : ∀ ε ∈ Icc εa εb, ContDiffOn ℝ 3 (ωC ε) (Icc 0 H))
      (hφC : ∀ ε ∈ Icc εa εb, ContDiffOn ℝ 3 (φC ε) (Icc 0 H))
      (hωC0 : ∀ ε ∈ Icc εa εb, ωC ε 0=0)
      (hrC0 : ∀ ε ∈ Icc εa εb, derivWithin (rC ε) (Icc 0 H) 0=1/2)
      (hK : ∀ ε ∈ Icc εa εb, ckNorm 3 H (φC ε)+ckNorm 3 H (ωC ε)+ckNorm 4 H (rC ε) ≤ KC)
    (hrData : ∀ ε ∈ Icc εa εb, ∀ y ∈ Icc 0 H,
      rC ε y=r (toUV N (uEps ε,uEps ε+y)))
    (hφData : ∀ ε ∈ Icc εa εb, ∀ y ∈ Icc 0 H,
      φC ε y=(1-ε)*φ (toUV N (uEps ε,uEps ε+y)))
    (hRayC : ∀ ε ∈ Icc εa εb, ∀ y ∈ Icc 0 H,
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
      ∀ p ∈ K, r' p=R p ∧ ω' p=W p ∧ φ' p=F p := by
  obtain ⟨U,Vstar,C_I,C_H,hU,hVstar,hCI,hCH,produce⟩ :=
    B0ChainANinth.b0Sol_source N hn Λ hΛ
  refine ⟨min U (1/2),Vstar,lt_min hU (by norm_num),hVstar,?_⟩
  intro uIn V0 hu huIn hV0 hVstar
  obtain ⟨ΩI,rI,φI,ΩV,rV,φV,h31,h41,Ω2,r,φ,hs⟩ :=
    produce uIn V0 (hu.trans (min_le_left _ _)) huIn hV0 hVstar
  refine ⟨Ω2,r,φ,hs,?_⟩
  intro KC εa εb ε₂ εStar P hab hJ hKC
  have huIn1 : |uIn| < 1 := (hu.trans (min_le_right _ _)).trans_lt (by norm_num)
  obtain ⟨C,hC,H,hH,hH0,hwidth,δ,hδ,hδH,assemble⟩ := bnc09RpLoc_of_inputs
    (b0Par_c_pos N hn).le hΛ hab hJ huIn huIn1 hKC
  refine ⟨C,hC,H,hH,hH0,hwidth,δ,hδ,hδH,?_⟩
  intro rC ωC φC hrC hωC hφC hωC0 hrC0 hK hrData hφData hRayC
  apply assemble rC ωC φC hrC hωC hφC hωC0 hrC0 hK
  · intro ε hε
    exact bn06_canonical_cone_jets hn hΛ hab hJ huIn huIn1 hV0 hε hH hH0
      hs (hrData ε hε) (hφData ε hε) (hωC ε hε) (hωC0 ε hε) (by
        simpa only [show (2:ℕ)=1+1 from rfl, iteratedDerivWithin_succ,
          iteratedDerivWithin_one,iteratedDerivWithin_zero] using hRayC ε hε)
  · exact hRayC

end CriticalCollapse.BnChainA
