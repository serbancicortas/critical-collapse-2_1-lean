module

public import CriticalCollapse.Proofs.Ext.LinearODE

@[expose] public section

/-!
# Transport uniqueness component for BN-08

The source derives regular linear transport equations for transverse jets along a null segment in
 L276-L282.  This file records the ODE uniqueness step once
those equations have been obtained; deriving the jet equations from the double-null PDE and
proving the piecewise Cᵏ pasting conclusion remain open here.
-/

namespace CriticalCollapse
namespace Ode2

open Set

/-- Graph node BN-08 ( L276-L282): two transverse-jet vectors solving the
same regular linear transport system on a compact segment and agreeing at one point agree all
along the segment. This is the ODE uniqueness step of the characteristic gluing argument. -/
theorem bn08_transport_agreement
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b τ : ℝ} {Aop : ℝ → E →L[ℝ] E} {f : ℝ → E} {y z : ℝ → E}
    (hA : ContinuousOn Aop (Icc a b)) (hτ : τ ∈ Icc a b)
    (hy : ∀ t ∈ Icc a b,
      HasDerivWithinAt y (Aop t (y t) + f t) (Icc a b) t)
    (hz : ∀ t ∈ Icc a b,
      HasDerivWithinAt z (Aop t (z t) + f t) (Icc a b) t)
    (hinit : y τ = z τ) : EqOn y z (Icc a b) :=
  CriticalCollapse.Ext.linearODE_unique hA hτ hy hz hinit

end Ode2
end CriticalCollapse
