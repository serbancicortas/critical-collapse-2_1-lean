module

public import CriticalCollapse.Proofs.BnChainA.LimitConstruction
public import CriticalCollapse.Proofs.BnChainA.LoopConclusions

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology GtCt14 Loc4Thm171 CentreExt Bnc04b Bnc04c Bnc04d Bnc04e

/-- Graph node BNC09-Rp-LOC#limit-c3, affine resolvent identity
: an actual affine fixed point equals the
inverse applied to its forcing, with no new equation hypothesis. -/
theorem bnc09RpLoc_affine_inverse
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (hA : IsUnit (1-A)) {Z b : E} (hZ : Z=A Z+b) :
    Z=Ring.inverse (1-A) b := by
  have he : (1-A) Z=b := by
    change Z-A Z=b
    exact sub_eq_iff_eq_add.mpr (hZ.trans (add_comm _ _))
  obtain ⟨u,hu⟩ := hA
  rw [← he,← hu,Ring.inverse_unit]
  exact (congrArg (fun f : E →L[ℝ] E => f Z) u.inv_mul).symm

/-- Graph node BNC09-Rp-LOC#limit-c3, complete analytic conclusion
. One constructed subsequence supplies the solution,
prescribed traces, all metric and scalar jets, unchanged norm, seam
pasting, and every literal A_n/b_n/Z_n/source-row/radius-ratio limit.
The resolvent identities and closed-corner Cauchy/continuity clauses are
explicit. This is an analytic theorem on actual supplied approximants;
its canonical-family and graph-predecessor applications are separate. -/
theorem bnc09RpLoc_limit_all_clauses {c η η₀ Λ θ θ₀ C : ℝ}
    (hη : 0 < η) (hηη₀ : η ≤ η₀) (hC : 0 ≤ C)
    (hθ : 0 ≤ θ) (hθθ₀ : θ ≤ θ₀) (hθ₀ : θ₀ < 1/2)
    (hsmall : (0.40:ℝ)*((1+θ₀)/(1-θ₀))^4 ≤ 1/2)
    {rn ωn φn : ℕ → ℝ × ℝ → ℝ} {rS ωS φS : ℝ × ℝ → ℝ}
    {rC ωC φC : ℝ → ℝ}
    (hs : ∀ n, IsDoubleNullSolution 3 Λ (bncQuadrant c η)
      (fun p => Real.exp (ωn n p)) (rn n) (φn n))
    (gn : ∀ n, CornerGeometry c η (rn n) ((1-θ)/2) ((1+θ)/2))
    (hbound : ∀ n, Inv.fieldCkNorm 3 (bncQuadrant c η) (φn n)+
      Inv.fieldCkNorm 3 (bncQuadrant c η) (ωn n)+
      Inv.fieldCkNorm 4 (bncQuadrant c η) (rn n) ≤ C)
    (hrS : ContDiffOn ℝ 4 rS (centreTriangle (c-η₀) (c+η₀)))
    (hwS : ContDiffOn ℝ 3 ωS (centreTriangle (c-η₀) (c+η₀)))
    (hpS : ContDiffOn ℝ 3 φS (centreTriangle (c-η₀) (c+η₀)))
    (hrC : ContDiffOn ℝ 4 rC (Icc 0 η))
    (hwC : ContDiffOn ℝ 3 ωC (Icc 0 η))
    (hpC : ContDiffOn ℝ 3 φC (Icc 0 η))
    {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) (hρη : ∀ n, ρ n ≤ η)
    (hbase : ∀ n, EqOn (rn n) rS (Icc (c-η) c ×ˢ Icc c (c+ρ n)) ∧
      EqOn (ωn n) ωS (Icc (c-η) c ×ˢ Icc c (c+ρ n)) ∧
      EqOn (φn n) φS (Icc (c-η) c ×ˢ Icc c (c+ρ n)))
    (hrcone : Tendsto (fun n => YClass.ckNorm 4 η
      ((fun y => rn n (c,c+y))-rC)) atTop (𝓝 0))
    (hwcone : Tendsto (fun n => YClass.ckNorm 3 η
      ((fun y => ωn n (c,c+y))-ωC)) atTop (𝓝 0))
    (hpcone : Tendsto (fun n => YClass.ckNorm 3 η
      ((fun y => φn n (c,c+y))-φC)) atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (r ω φ : ℝ × ℝ → ℝ), StrictMono σ ∧
      IsDoubleNullSolution 3 Λ (bncQuadrant c η) (fun p => Real.exp (ω p)) r φ ∧
      ContDiffOn ℝ 3 ω (bncQuadrant c η) ∧
      UniformJetLimit 4 (bncQuadrant c η) (fun n => rn (σ n)) r ∧
      UniformJetLimit 3 (bncQuadrant c η) (fun n => ωn (σ n)) ω ∧
      UniformJetLimit 3 (bncQuadrant c η) (fun n => φn (σ n)) φ ∧
      (∀ u ∈ Icc (c-η) c, r (u,c)=rS (u,c) ∧ ω (u,c)=ωS (u,c) ∧ φ (u,c)=φS (u,c)) ∧
      (∀ y ∈ Icc 0 η, r (c,c+y)=rC y ∧ ω (c,c+y)=ωC y ∧ φ (c,c+y)=φC y) ∧
      (∀ p ∈ bncQuadrant c η, (p.2-p.1)/4 ≤ r p) ∧
      Inv.fieldCkNorm 3 (bncQuadrant c η) φ+Inv.fieldCkNorm 3 (bncQuadrant c η) ω+
        Inv.fieldCkNorm 4 (bncQuadrant c η) r ≤ C ∧
      ContDiffOn ℝ 4 (fun p => if p.2 ≤ c then rS p else r p)
        (centreTriangle (c-η) c ∪ bncQuadrant c η) ∧
      ContDiffOn ℝ 3 (fun p => if p.2 ≤ c then ωS p else ω p)
        (centreTriangle (c-η) c ∪ bncQuadrant c η) ∧
      ContDiffOn ℝ 3 (fun p => if p.2 ≤ c then φS p else φ p)
        (centreTriangle (c-η) c ∪ bncQuadrant c η) ∧
      ∃ (g : CornerGeometry c η r ((1-θ)/2) ((1+θ)/2))
        (hφ : ContDiffOn ℝ 3 φ (bncQuadrant c η)),
      Tendsto (fun n => borelCornerOperator hη (gn (σ n))) atTop (𝓝 (borelCornerOperator hη g)) ∧
      (∀ (vertical : Bool) (q : ℝ) (hq : 0 < q),
        Tendsto (fun n => borelSourceRow hη (gn (σ n)) vertical hq) atTop
          (𝓝 (borelSourceRow hη g vertical hq))) ∧
      TendstoUniformlyOn (fun n => thirdSource02 (bncQuadrant c η) (rn (σ n)) (φn (σ n)))
        (thirdSource02 (bncQuadrant c η) r φ) atTop (bncQuadrant c η) ∧
      TendstoUniformlyOn (fun n => thirdSource11 (bncQuadrant c η) (rn (σ n)) (φn (σ n)))
        (thirdSource11 (bncQuadrant c η) r φ) atTop (bncQuadrant c η) ∧
      TendstoUniformlyOn (fun n => thirdSource20 (bncQuadrant c η) (rn (σ n)) (φn (σ n)))
        (thirdSource20 (bncQuadrant c η) r φ) atTop (bncQuadrant c η) ∧
      Tendsto (fun n => actualBorelCornerForcing hη (gn (σ n)) (hs (σ n)).2.2.2.2.1) atTop
        (𝓝 (actualBorelCornerForcing hη g hφ)) ∧
      Tendsto (fun n => actualBorelJet hη (hs (σ n)).2.2.2.2.1) atTop (𝓝 (actualBorelJet hη hφ)) ∧
      Tendsto (fun n => actualBorelEdges hη (hs (σ n)).2.2.2.2.1) atTop (𝓝 (actualBorelEdges hη hφ)) ∧
      TendstoUniformlyOn (fun n p => rn (σ n) p/r p) (fun _ => 1) atTop
        (bncPuncturedQuadrant c η) ∧
      (∀ n, actualBorelJet hη (hs (σ n)).2.2.2.2.1 =
        Ring.inverse (1-borelCornerOperator hη (gn (σ n)))
          (actualBorelCornerForcing hη (gn (σ n)) (hs (σ n)).2.2.2.2.1)) ∧
      actualBorelJet hη hφ = Ring.inverse (1-borelCornerOperator hη g)
        (actualBorelCornerForcing hη g hφ) ∧
      UniformJetCauchy 3 (bncQuadrant c η) (fun n => φn (σ n)) ∧
      ContinuousOn (transportJets (bncQuadrant c η) φ).1 (bncQuadrant c η) ∧
      ContinuousOn (transportJets (bncQuadrant c η) φ).2.1 (bncQuadrant c η) ∧
      ContinuousOn (transportJets (bncQuadrant c η) φ).2.2.1 (bncQuadrant c η) ∧
      ContinuousOn (transportJets (bncQuadrant c η) φ).2.2.2 (bncQuadrant c η) := by
  obtain ⟨σ,r,ω,φ,hσ,hsol,hw3,lr,lw,lp,ed,cd,lo,nb,pr,pw,pp⟩ :=
    bnc09RpLoc_limit_construction hη hηη₀ hC hθ hθθ₀ hθ₀ hsmall hs gn hbound
      hrS hwS hpS hrC hwC hpC hρ hρη hbase hrcone hwcone hpcone
  let Q := bncQuadrant c η
  have hp : ContDiffOn ℝ 3 φ Q := hsol.2.2.2.2.1
  have gr : CornerGeometry c η r ((1-θ)/2) ((1+θ)/2) := by
    refine ⟨hsol.2.2.2.1.of_le (by norm_num),?_,by linarith,?_⟩
    · have hc : (c,c) ∈ Q := ⟨⟨by linarith,le_rfl⟩,le_rfl,by linarith⟩
      have hh := lr.tendsto.tendsto_at hc
      have he : (fun n => rn (σ n) (c,c))=fun _ => (0:ℝ) := funext (fun n => (gn (σ n)).corner)
      rw [he] at hh
      exact tendsto_nhds_unique hh tendsto_const_nhds
    · intro p hp'
      have hU := (lr.2.1.tendsto.tendsto_at hp').neg
      have hV := lr.2.2.tendsto.tendsto_at hp'
      exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds hU
          (Eventually.of_forall (fun n => ((gn (σ n)).slopes p hp').1)),
        le_of_tendsto hU (Eventually.of_forall (fun n => ((gn (σ n)).slopes p hp').2.1)),
        le_of_tendsto_of_tendsto tendsto_const_nhds hV
          (Eventually.of_forall (fun n => ((gn (σ n)).slopes p hp').2.2.1)),
        le_of_tendsto hV (Eventually.of_forall (fun n => ((gn (σ n)).slopes p hp').2.2.2))⟩
  have quarter {s : ℝ × ℝ → ℝ}
      (g : CornerGeometry c η s ((1-θ)/2) ((1+θ)/2)) :
      CornerGeometry c η s (1/4) ((1+θ)/2) := by
    refine ⟨g.regular,g.corner,by norm_num,?_⟩
    intro p hp'
    obtain ⟨a,b,d,e⟩ := g.slopes p hp'
    exact ⟨by linarith,b,by linarith,e⟩
  have ll := bnc09RpLoc_literal_loop_limits hη (quarter gr) (fun n => quarter (gn (σ n)))
    hp (fun n => (hs (σ n)).2.2.2.2.1)
    (uniformJetLimit_mono (by norm_num : 3 ≤ 4) lr) lp
  have wave (n : ℕ) (p : ℝ × ℝ) (hp' : p ∈ bncPuncturedQuadrant c η) :
      2*rn (σ n) p*partialU Q (partialV Q (φn (σ n))) p+
      partialU Q (rn (σ n)) p*partialV Q (φn (σ n)) p+
      partialV Q (rn (σ n)) p*partialU Q (φn (σ n)) p=0 := by
    linear_combination ((hs (σ n)).2.2.2.2.2.2 p hp'.1).1
  have wave0 (p : ℝ × ℝ) (hp' : p ∈ bncPuncturedQuadrant c η) :
      2*r p*partialU Q (partialV Q φ) p+
      partialU Q r p*partialV Q φ p+partialV Q r p*partialU Q φ p=0 := by
    linear_combination (hsol.2.2.2.2.2.2 p hp'.1).1
  have invn (n : ℕ) := bnc09RpLoc_affine_inverse _
    (bnc0904_borel_resolvent hη (gn (σ n)) hθ hθθ₀ hθ₀ hsmall).1
    (bnc0904_actual_borel_fixedPoint hη (gn (σ n)) (hs (σ n)).2.2.2.2.1 (wave n))
  have inv0 := bnc09RpLoc_affine_inverse _
    (bnc0904_borel_resolvent hη gr hθ hθθ₀ hθ₀ hsmall).1
    (bnc0904_actual_borel_fixedPoint hη gr hp wave0)
  have ct := bnc0904_transportJets_continuous (bnc0904_closed_calculus c hη).1 hp
  exact ⟨σ,r,ω,φ,hσ,hsol,hw3,lr,lw,lp,ed,cd,lo,nb,pr,pw,pp,
    gr,hp,ll.1,ll.2.1,ll.2.2.1,ll.2.2.2.1,ll.2.2.2.2.1,ll.2.2.2.2.2.1,
    ll.2.2.2.2.2.2.1,ll.2.2.2.2.2.2.2.1,ll.2.2.2.2.2.2.2.2,invn,inv0,
    uniformJetLimit_cauchy lp,ct⟩

end CriticalCollapse.BnChainA
