module

public import CriticalCollapse.Proofs.Mgp282.FlowCalculus

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L628–629): when generators
are labelled by their initial radius, the initial label Jacobian is one,
including the endpoints of the radial label interval. -/
lemma flowMap_initial_jacobian {V : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}
    {s c d : ℝ} (hcd : c < d) (hρ : DifferentiableOn ℝ ρ V)
    (hm : MapsTo (fun x => (s,x)) (Icc c d) V)
    (hi : ∀ x ∈ Icc c d, ρ (s,x) = x) :
    ∀ x ∈ Icc c d, partialV V ρ (s,x) = 1 := by
  intro x hx
  have hd := (hρ (s,x) (hm hx)).hasFDerivWithinAt.comp_hasDerivWithinAt x
    ((hasDerivWithinAt_const x (Icc c d) s).prodMk (hasDerivWithinAt_id x (Icc c d))) hm
  have he : EqOn id (fun t => ρ (s,t)) (Icc c d) := fun t ht => (hi t ht).symm
  have hd' := hd.congr (fun t ht => he ht) (he hx)
  have hv := hd'.derivWithin (uniqueDiffOn_Icc hcd x hx)
  change derivWithin id (Icc c d) x = _ at hv
  rw [derivWithin_id x (Icc c d) (uniqueDiffOn_Icc hcd x hx)] at hv
  exact hv.symm

end CriticalCollapse.Mgp282
