module

public import CriticalCollapse.Proofs.BnChainA.ForcingLimit
public import CriticalCollapse.Proofs.BnChainA.ResolventLimit
public import CriticalCollapse.Proofs.BnChainA.CompactLimit
public import CriticalCollapse.Proofs.BnChainA.ScalarUpgrade
public import CriticalCollapse.Proofs.Bnc04e.ActualFixedPoint
public import CriticalCollapse.Proofs.Bnc04e.Stability

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology GtCt14 Loc4Thm171 Bnc04b Bnc04c Bnc04d Bnc04e

/-- Graph node BNC09-Rp-LOC#limit-c3, independence of norm witnesses
: the ordinary integral operator depends on
the radius, not on which valid lower and upper slope bounds certify it. -/
theorem bnc09RpLoc_operator_bounds_irrelevant {c η m M m' M' : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry c η r m M) (g' : CornerGeometry c η r m' M') :
    borelCornerOperator hη g = borelCornerOperator hη g' := by
  rfl

/-- Graph node BNC09-Rp-LOC#limit-c3, actual scalar loop limit
: source slope bounds and C1 radius
convergence give convergence of the actual operators; C2/C3 compactness
gives convergence of the actual lower forcing. Convergent prescribed edge
jets then give convergence of the actual third scalar jet in the pointwise
Banach carrier. No third derivative of the limit scalar is assumed. -/
theorem bnc09RpLoc_actual_scalar_loop_limit {c η θ θ₀ : ℝ} (hη : 0 < η)
    (hθ : 0 ≤ θ) (hθθ₀ : θ ≤ θ₀) (hθ₀ : θ₀ < 1/2)
    (hsmall : (0.40:ℝ)*((1+θ₀)/(1-θ₀))^4 ≤ 1/2)
    {r φ : ℝ × ℝ → ℝ} {rn φn : ℕ → ℝ × ℝ → ℝ}
    (gr : CornerGeometry c η r ((1-θ)/2) ((1+θ)/2))
    (gn : ∀ n, CornerGeometry c η (rn n) ((1-θ)/2) ((1+θ)/2))
    (hφ : ContDiffOn ℝ 2 φ (bncQuadrant c η))
    (hφn : ∀ n, ContDiffOn ℝ 3 (φn n) (bncQuadrant c η))
    (lr : UniformJetLimit 3 (bncQuadrant c η) rn r)
    (lp : UniformJetLimit 2 (bncQuadrant c η) φn φ)
    (hWave : ∀ n p, p ∈ bncPuncturedQuadrant c η →
      2*rn n p*partialU (bncQuadrant c η) (partialV (bncQuadrant c η) (φn n)) p +
      partialU (bncQuadrant c η) (rn n) p*partialV (bncQuadrant c η) (φn n) p +
      partialV (bncQuadrant c η) (rn n) p*partialU (bncQuadrant c η) (φn n) p = 0)
    (he : ∃ e, Tendsto (fun n => actualBorelEdges hη (hφn n)) atTop (𝓝 e)) :
    ∃ Z, Tendsto (fun n => actualBorelJet hη (hφn n)) atTop (𝓝 Z) := by
  let Q := bncQuadrant c η
  have hu : UniqueDiffOn ℝ Q := (bnc0904_closed_calculus c hη).1
  have hm : (1:ℝ)/4 ≤ (1-θ)/2 := by linarith
  have toQuarter {s : ℝ × ℝ → ℝ}
      (g : CornerGeometry c η s ((1-θ)/2) ((1+θ)/2)) :
      CornerGeometry c η s (1/4) ((1+θ)/2) := by
    refine ⟨g.regular,g.corner,by norm_num,?_⟩
    intro p hp
    have hh := g.slopes p hp
    exact ⟨hm.trans hh.1,hh.2.1,hm.trans hh.2.2.1,hh.2.2.2⟩
  let gr4 := toQuarter gr
  let gn4 := fun n => toQuarter (gn n)
  have hgrad := bnc09RpLoc_gradient_of_coordinate_limit (uniformJetLimit_mono (by norm_num : 1 ≤ 3) lr)
  have hA := bnc09RpLoc_actual_corner_operator_limit hη gr4 gn4 hgrad
  have hAeq (n : ℕ) : borelCornerOperator hη (gn4 n) = borelCornerOperator hη (gn n) :=
    bnc09RpLoc_operator_bounds_irrelevant hη _ _
  have hAeq0 : borelCornerOperator hη gr4 = borelCornerOperator hη gr :=
    bnc09RpLoc_operator_bounds_irrelevant hη _ _
  simp only [hAeq,hAeq0] at hA
  obtain ⟨e,he⟩ := he
  have scont (n : ℕ) := bnc0904_sources_continuous hu (gn n).regular (hφn n)
  obtain ⟨l02,l11,l20⟩ := bnc09RpLoc_sources_uniform_limit
    (isCompact_Icc.prod isCompact_Icc) hu (fun n => (gn n).regular)
    (fun n => (hφn n).of_le (by norm_num)) gr.regular hφ lr lp
  have c02 := l02.continuousOn (Frequently.of_forall (fun n => (scont n).1))
  have c11 := l11.continuousOn (Frequently.of_forall (fun n => (scont n).2.1))
  have c20 := l20.continuousOn (Frequently.of_forall (fun n => (scont n).2.2))
  have h02 := bnc09RpLoc_closedBorel_field_limit (fun n => (scont n).1) c02 l02
  have h11 := bnc09RpLoc_closedBorel_field_limit (fun n => (scont n).2.1) c11 l11
  have h20 := bnc09RpLoc_closedBorel_field_limit (fun n => (scont n).2.2) c20 l20
  let b := borelCornerForcing hη gr e (closedBorelField c02) (closedBorelField c11) (closedBorelField c20)
  have hb4 := bnc09RpLoc_actual_forcing_limit hη gr4 gn4 hgrad he h02 h11 h20
  have hb : Tendsto (fun n => actualBorelCornerForcing hη (gn n) (hφn n)) atTop (𝓝 b) := by
    exact hb4
  obtain ⟨Z,hZ,_⟩ := bnc0904_borel_affine_solution hη gr hθ hθθ₀ hθ₀ hsmall b
  have hres (n : ℕ) := bnc0904_borel_resolvent hη (gn n) hθ hθθ₀ hθ₀ hsmall
  have hlim := bnc0904_resolvent_stability
    (fun n => borelCornerOperator hη (gn n)) (borelCornerOperator hη gr)
    (fun n => actualBorelCornerForcing hη (gn n) (hφn n)) b Z
    (fun n => actualBorelJet hη (hφn n))
    (4+17*cornerScale θ+20*(cornerScale θ)^2+50*(cornerScale θ)^3)
    (fun n => (hres n).1) (fun n => (hres n).2) hA hb hZ.1
    (fun n => bnc0904_actual_borel_fixedPoint hη (gn n) (hφn n) (hWave n))
  exact ⟨Z,hlim.2⟩

end CriticalCollapse.BnChainA
