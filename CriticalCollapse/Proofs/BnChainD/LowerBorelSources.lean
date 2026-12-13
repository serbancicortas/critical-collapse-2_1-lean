module

public import CriticalCollapse.Proofs.BnChainD.SecondSourceLimits
public import CriticalCollapse.Proofs.Axc2b167.SourceData

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainD
open Set Filter Topology GtCt14 Bnc04b Bnc04c Bnc04d Bnc04e Defs146

/-- Graph node BNC09-06: construct the
ACTUAL lower source fields in the pointwise Borel Banach carrier
and derive their norm convergence from radius C2 and scalar C1
convergence. Both closed-to-punctured derivative transfers occur
inside the proof. No source representative, norm convergence or
second derivative of the limiting scalar is an input. -/
theorem bnc0906_lower_borel_sources {c η : ℝ} (hη : 0 < η)
    {rn fn : ℕ → ℝ × ℝ → ℝ} {r f : ℝ × ℝ → ℝ}
    (hrn : ∀ n, ContDiffOn ℝ 2 (rn n) (bncQuadrant c η))
    (hfn : ∀ n, ContDiffOn ℝ 1 (fn n) (bncQuadrant c η))
    (hr : ContDiffOn ℝ 2 r (bncQuadrant c η)) (hf : ContDiffOn ℝ 1 f (bncQuadrant c η))
    (lr : UniformJetLimit 2 (bncQuadrant c η) rn r)
    (lf : UniformJetLimit 1 (bncQuadrant c η) fn f) :
    ∃ (L1n L2n : ℕ → QuadrantBorel c η) (L1 L2 : QuadrantBorel c η),
      (∀ n, Continuous (fun p => L1n n p) ∧ Continuous (fun p => L2n n p)) ∧
      (∀ n, ∀ p : bncPuncturedQuadrant c η,
        L1n n p=axc2bL1 (bncPuncturedQuadrant c η) (rn n) (fn n) p ∧
        L2n n p=axc2bL2 (bncPuncturedQuadrant c η) (rn n) (fn n) p) ∧
      (∀ p : bncPuncturedQuadrant c η,
        L1 p=axc2bL1 (bncPuncturedQuadrant c η) r f p ∧
        L2 p=axc2bL2 (bncPuncturedQuadrant c η) r f p) ∧
      Tendsto L1n atTop (𝓝 L1) ∧ Tendsto L2n atTop (𝓝 L2) := by
  have hD := (bnc0904_closed_calculus c hη).1
  have hS := (bnc0904_punctured_calculus c hη).1
  have cn (n : ℕ) := gtCtAxc2b_firstOrder_sources_continuous hD (hrn n) (hfn n)
  have cb := gtCtAxc2b_firstOrder_sources_continuous hD hr hf
  let L1n := fun n => closedBorelField (cn n).1
  let L2n := fun n => closedBorelField (cn n).2
  let L1 := closedBorelField cb.1
  let L2 := closedBorelField cb.2
  have values {R F : ℝ × ℝ → ℝ} (cR : ContDiffOn ℝ 2 R (bncQuadrant c η))
      (cF : ContDiffOn ℝ 1 F (bncQuadrant c η)) (p : bncPuncturedQuadrant c η) :
      axc2bL1 (bncQuadrant c η) R F p=axc2bL1 (bncPuncturedQuadrant c η) R F p ∧
      axc2bL2 (bncQuadrant c η) R F p=axc2bL2 (bncPuncturedQuadrant c η) R F p := by
    have e1 := bnc0904_first_subset (S := bncPuncturedQuadrant c η)
      sdiff_subset hS (cF.differentiableOn one_ne_zero)
    have e2 := bnc0904_second_subset (S := bncPuncturedQuadrant c η) sdiff_subset hS hD cR
    have eU (g : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) : partialU D g=Ode4.jetPartial D (1,0) g := rfl
    have eV (g : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) : partialV D g=Ode4.jetPartial D (0,1) g := rfl
    constructor
    · simp only [axc2bL1,eU,eV,e2 (1,0) (1,0) p.property,e2 (1,0) (0,1) p.property,
        e1 (0,1) p.property,e1 (1,0) p.property]
    · simp only [axc2bL2,eU,eV,e2 (0,1) (1,0) p.property,e2 (0,1) (0,1) p.property,
        e1 (0,1) p.property,e1 (1,0) p.property]
  obtain ⟨l1,l2⟩ := bnc0906_second_lower_sources_limit
    (bnc0904_closed_calculus c hη).2 hD hrn hfn hr hf lr lf
  refine ⟨L1n,L2n,L1,L2,?_,?_,?_,?_,?_⟩
  · intro n
    exact ⟨((cn n).1.mono sdiff_subset).domRestrict,((cn n).2.mono sdiff_subset).domRestrict⟩
  · intro n p
    exact values (hrn n) (hfn n) p
  · exact values hr hf
  · exact BnChainA.bnc09RpLoc_closedBorel_field_limit (fun n => (cn n).1) cb.1 l1
  · exact BnChainA.bnc09RpLoc_closedBorel_field_limit (fun n => (cn n).2) cb.2 l2

end CriticalCollapse.BnChainD
