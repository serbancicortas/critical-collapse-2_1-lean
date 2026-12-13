module

public import CriticalCollapse.Proofs.Calc.OneSide
public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology

/-- Graph node BNC-05#extension, continuous extension step
: uniform continuity on a dense subset
of the closed polygon gives a continuous extension of each jet. -/
theorem bnc05_uniform_extension {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [CompleteSpace F] {s T : Set E} {f : E → F}
    (hTs : T ⊆ closure s) (hf : UniformContinuousOn f s) :
    ∃ g : E → F, EqOn g f s ∧ ContinuousOn g T := by
  have hlimit (x : E) (hx : x ∈ T) : ∃ L, Tendsto f (𝓝[s] x) (𝓝 L) := by
    have : NeBot (𝓝[s] x) := mem_closure_iff_nhdsWithin_neBot.mp (hTs hx)
    have hc : Cauchy (𝓝[s] x) := cauchy_nhds.mono nhdsWithin_le_nhds
    exact CompleteSpace.complete (hc.map_of_le hf inf_le_right)
  exact ⟨extendFrom s f, extendFrom_extends hf.continuousOn,
    continuousOn_extendFrom hTs hlimit⟩

/-- Graph node BNC-05#extension, classical boundary-derivative step
: all uniformly continuous Frechet
jets through order k on the dense convex-side carrier extend to the
closed convex carrier as its actual within-domain derivatives.
This includes the vertex and the top edge. -/
theorem bnc05_classical_extension {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s T : Set E} (hT : Convex ℝ T) (hint : (interior T).Nonempty)
    (hIs : interior T ⊆ s) {k : ℕ} {f : E → F}
    (hf : ContDiffOn ℝ k f s) (huf : UniformContinuousOn f s)
    (hu : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      UniformContinuousOn (iteratedFDerivWithin ℝ j f s) s) :
    ∃ g : E → F, EqOn g f s ∧ ContDiffOn ℝ k g T := by
  have hTs : T ⊆ closure s := by
    have hcl : T ⊆ closure (interior T) := by
      rw [hT.closure_interior_eq_closure_of_nonempty_interior hint]
      exact subset_closure
    exact hcl.trans (closure_mono hIs)
  obtain ⟨g,heg,hgc⟩ := bnc05_uniform_extension hTs huf
  have hegI : EqOn g f (interior T) := fun x hx => heg (hIs hx)
  have hgI : ContDiffOn ℝ k g (interior T) := (hf.mono hIs).congr hegI
  refine ⟨g,heg,Calc.contDiffOn_of_continuous_extension hT hint hgI hgc ?_⟩
  intro j hj hjk
  obtain ⟨G,heG,hCG⟩ := bnc05_uniform_extension hTs (hu j hj hjk)
  refine ⟨G,hCG,fun x hx => ?_⟩
  rw [heG (hIs hx), iteratedFDerivWithin_congr hegI hx]
  apply iteratedFDerivWithin_congr_set
  have h₁ : s ∈ 𝓝 x := mem_of_superset (isOpen_interior.mem_nhds hx) hIs
  have h₂ : interior T ∈ 𝓝 x := isOpen_interior.mem_nhds hx
  filter_upwards [h₁,h₂] with y hy₁ hy₂
  exact propext ⟨fun _ => hy₂,fun _ => hy₁⟩

/-- Graph node BNC-05#extension, persistence of equations and
centre conditions: a continuous
identity on the dense carrier holds on the closed carrier. Apply to
the multiplied scalar equation at the centre, avoiding division by
its vanishing radius. -/
theorem bnc05_equation_on_closure {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] [T2Space F] {s T : Set E} {f g : E → F}
    (hsT : s ⊆ T) (hTs : T ⊆ closure s)
    (hf : ContinuousOn f T) (hg : ContinuousOn g T) (he : EqOn f g s) :
    EqOn f g T :=
  he.of_subset_closure hf hg hsT hTs

/-- Graph node BNC-05#extension, persistence of the Lipschitz
second-jet bound: its continuous
extension to the closed polygon has the very same Lipschitz
constant. -/
theorem bnc05_lipschitz_extension {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {s T : Set E} {g : E → F} {C : NNReal}
    (hTs : T ⊆ closure s) (hg : ContinuousOn g (closure s))
    (hLip : LipschitzOnWith C g s) : LipschitzOnWith C g T :=
  (hLip.closure hg).mono hTs

end CriticalCollapse.BnChainD
