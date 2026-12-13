module

public import CriticalCollapse.Proofs.BnChainA.CompleteLimit
public import CriticalCollapse.Proofs.BnChainA.GeometryRestriction
public import CriticalCollapse.Proofs.BnChainA.DataRestriction

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology GtCt14 Loc4Thm171 CentreExt Bnc04b Bnc04c Bnc04d Bnc04e
open B03265 Gcc258 SmallSet2.Unique GGGou2

/-- Graph node BNC09-Rp-LOC#limit-c3, canonical-family application
. From actual supplied approximant solutions
with the canonical Sigma base, the common uniform bound and the actual
prescribed cone convergence, choose one smaller common width before the
family, epsilon or the index cutoff. Reindex n >= n0(epsilon), derive all
corner geometry, and construct the full limit with all intermediate
convergence clauses. This analytic application does not assert the
unproved GT-10 strip construction of the supplied approximants. -/
theorem bnc09RpLoc_canonical_limit_from_approximants
    {q Λ uIn εa εb ε₂ εStar C H : ℝ} {P : ℝ → Prop}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (Elem.eps1 uIn) ε₂ εStar P))
    (huIn : uIn < 0) (huIn1 : |uIn| < 1) (hC : 0 ≤ C) (hH : 0 < H)
    (hH0 : H ≤ bncCornerEta0 q Λ uIn εa εb) :
    ∃ (δ : ℝ) (hδ : 0 < δ), δ ≤ H ∧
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
  obtain ⟨δ,hδ,hδH,hGeom⟩ := bnc09RpLoc_common_geometry C H hC hH
  refine ⟨δ,hδ,hδH,?_⟩
  intro n₀ rA ωA φA rC ωC φC hs hb hbase hrC hwC hpC hcone ε hε
    c X rS ωS φS rn ωn φn
  have ge (n : ℕ) : n₀ ε ≤ n+n₀ ε := Nat.le_add_left _ _
  have solH (n : ℕ) : IsDoubleNullSolution 3 Λ (bncQuadrant c H)
      (fun p => Real.exp (ωn n p)) (rn n) (φn n) := hs ε hε _ (ge n)
  have rr (n : ℕ) : ContDiffOn ℝ 4 (rn n) (bncQuadrant c H) := (solH n).2.2.2.1
  have pp (n : ℕ) : ContDiffOn ℝ 3 (φn n) (bncQuadrant c H) := (solH n).2.2.2.2.1
  have ww (n : ℕ) : ContDiffOn ℝ 3 (ωn n) (bncQuadrant c H) := by
    have hh := (solH n).2.2.1.log (fun p _ => (Real.exp_pos (ωn n p)).ne')
    have he : (fun p => Real.log (Real.exp (ωn n p)))=ωn n := by
      funext p
      exact Real.log_exp _
    rwa [he] at hh
  obtain ⟨_,rs,ws,ps⟩ := bnc09RpLoc_reference_regular hq hΛ hab hJ huIn huIn1 hε
  obtain ⟨_,_,_,rz,ru,rv⟩ := bnc0903_reference_spec hq hΛ hab hJ huIn huIn1 hε
  have baseH (n : ℕ) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ H ∧
      EqOn (rn n) rS (Icc (c-H) c ×ˢ Icc c (c+ρ)) ∧
      EqOn (ωn n) ωS (Icc (c-H) c ×ˢ Icc c (c+ρ)) ∧
      EqOn (φn n) φS (Icc (c-H) c ×ˢ Icc c (c+ρ)) := hbase ε hε _ (ge n)
  choose ρ hρ hρH er ew ep using baseH
  have corner (n : ℕ) : rn n (c,c)=0 ∧
      partialU (bncQuadrant c H) (rn n) (c,c)=-(1/2:ℝ) ∧
      partialV (bncQuadrant c H) (rn n) (c,c)=(1/2:ℝ) := by
    have hu : c ∈ Icc (c-H) c := ⟨by linarith,le_rfl⟩
    have jets := bnc09RpLoc_E1_jets_of_base hH (hρ n) hH0 (hρH n)
      ((rr n).of_le (by norm_num)) (rs.of_le (by norm_num)) (er n) c hu
    exact ⟨(er n ⟨hu,le_rfl,by linarith [hρ n]⟩).trans rz,
      (jets [true] (by decide)).trans ru,(jets [false] (by decide)).trans rv⟩
  have nr (n : ℕ) : Inv.fieldCkNorm 4 (bncQuadrant c H) (rn n) ≤ C := by
    have hh := hb ε hε _ (ge n)
    linarith [Inv.fieldCkNorm_nonneg 3 (bncQuadrant c H) (φn n),
      Inv.fieldCkNorm_nonneg 3 (bncQuadrant c H) (ωn n)]
  let gn (n : ℕ) := hGeom δ hδ le_rfl c (rn n) (rr n)
    (corner n).1 (corner n).2.1 (corner n).2.2 (nr n)
  have sub : bncQuadrant c δ ⊆ bncQuadrant c H := by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1],hp.1.2⟩,hp.2.1,by linarith [hp.2.2]⟩
  let hn (n : ℕ) := Model2.isDoubleNullSolution_mono (solH n) sub
    (bnc0904_closed_calculus c hδ).1
  have bounds (n : ℕ) : Inv.fieldCkNorm 3 (bncQuadrant c δ) (φn n)+
      Inv.fieldCkNorm 3 (bncQuadrant c δ) (ωn n)+
      Inv.fieldCkNorm 4 (bncQuadrant c δ) (rn n) ≤ C := by
    have restrict {k : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ k f (bncQuadrant c H)) :=
      bnc09RpLoc_fieldCkNorm_restrict (bnc0904_closed_calculus c hH).2
        (bnc0904_closed_calculus c hH).1 (bnc0904_closed_calculus c hδ).1 sub (le_refl k) hf
    exact (add_le_add (add_le_add (restrict (pp n)) (restrict (ww n))) (restrict (rr n))).trans
      (hb ε hε _ (ge n))
  have baseδ (n : ℕ) : EqOn (rn n) rS (Icc (c-δ) c ×ˢ Icc c (c+min (ρ n) δ)) ∧
      EqOn (ωn n) ωS (Icc (c-δ) c ×ˢ Icc c (c+min (ρ n) δ)) ∧
      EqOn (φn n) φS (Icc (c-δ) c ×ˢ Icc c (c+min (ρ n) δ)) := by
    have ss : Icc (c-δ) c ×ˢ Icc c (c+min (ρ n) δ) ⊆ Icc (c-H) c ×ˢ Icc c (c+ρ n) := by
      intro p hp
      exact ⟨⟨by linarith [hp.1.1],hp.1.2⟩,hp.2.1,by linarith [hp.2.2,min_le_left (ρ n) δ]⟩
    exact ⟨(er n).mono ss,(ew n).mono ss,(ep n).mono ss⟩
  have hm : MapsTo (fun y : ℝ => (c,c+y)) (Icc 0 H) (bncQuadrant c H) := by
    intro y hy
    exact ⟨⟨by linarith,le_rfl⟩,by linarith [hy.1],by linarith [hy.2]⟩
  have rt (n : ℕ) : ContDiffOn ℝ 4 (fun y => rn n (c,c+y)) (Icc 0 H) :=
    (rr n).comp (by fun_prop) hm
  have wt (n : ℕ) : ContDiffOn ℝ 3 (fun y => ωn n (c,c+y)) (Icc 0 H) :=
    (ww n).comp (by fun_prop) hm
  have pt (n : ℕ) : ContDiffOn ℝ 3 (fun y => φn n (c,c+y)) (Icc 0 H) :=
    (pp n).comp (by fun_prop) hm
  have lt := (hcone ε hε).comp (tendsto_add_atTop_nat (n₀ ε))
  have lr : Tendsto (fun n => YClass.ckNorm 4 H ((fun y => rn n (c,c+y))-rC ε)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => YClass.ckNorm_nonneg) _ lt
    intro n
    dsimp only [Function.comp_def]
    linarith [YClass.ckNorm_nonneg (k := 3) (ℓ := H) (f := (fun y => φn n (c,c+y))-φC ε),
      YClass.ckNorm_nonneg (k := 3) (ℓ := H) (f := (fun y => ωn n (c,c+y))-ωC ε)]
  have lw : Tendsto (fun n => YClass.ckNorm 3 H ((fun y => ωn n (c,c+y))-ωC ε)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => YClass.ckNorm_nonneg) _ lt
    intro n
    dsimp only [Function.comp_def]
    linarith [YClass.ckNorm_nonneg (k := 3) (ℓ := H) (f := (fun y => φn n (c,c+y))-φC ε),
      YClass.ckNorm_nonneg (k := 4) (ℓ := H) (f := (fun y => rn n (c,c+y))-rC ε)]
  have lp : Tendsto (fun n => YClass.ckNorm 3 H ((fun y => φn n (c,c+y))-φC ε)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => YClass.ckNorm_nonneg) _ lt
    intro n
    dsimp only [Function.comp_def]
    linarith [YClass.ckNorm_nonneg (k := 4) (ℓ := H) (f := (fun y => rn n (c,c+y))-rC ε),
      YClass.ckNorm_nonneg (k := 3) (ℓ := H) (f := (fun y => ωn n (c,c+y))-ωC ε)]
  have rlim := bnc09RpLoc_ckNorm_restrict_limit hδ hδH rt (hrC ε hε) lr
  have wlim := bnc09RpLoc_ckNorm_restrict_limit hδ hδH wt (hwC ε hε) lw
  have plim := bnc09RpLoc_ckNorm_restrict_limit hδ hδH pt (hpC ε hε) lp
  have isub : Icc (0:ℝ) δ ⊆ Icc 0 H := fun y hy => ⟨hy.1,hy.2.trans hδH⟩
  refine ⟨hn,gn,?_⟩
  exact bnc09RpLoc_limit_all_clauses hδ (hδH.trans hH0) hC
    (by norm_num : (0:ℝ) ≤ 27/1000) le_rfl B05274.bnc0905_theta0.2.1
    B05274.bnc0905_theta0.2.2 hn gn bounds rs ws ps
    ((hrC ε hε).mono isub) ((hwC ε hε).mono isub) ((hpC ε hε).mono isub)
    (fun n => lt_min (hρ n) hδ) (fun n => min_le_right (ρ n) δ)
    baseδ rlim wlim plim

end CriticalCollapse.BnChainA
