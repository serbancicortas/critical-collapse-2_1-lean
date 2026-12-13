module

public import Mathlib
public import CriticalCollapse.Proofs.Ext.Gronwall
public import CriticalCollapse.Proofs.Ext.LinearODE
public import CriticalCollapse.Proofs.Ext.SchwarzPeano

@[expose] public section

/-!
# External nodes `EXT:gronwall`, `EXT:picard-lindelof`, `EXT:schwarz-peano`

The proofs are in `Proofs/Ext/*`. The theorems below restate the three source
conclusions under names corresponding to their graph nodes.
-/

namespace CriticalCollapse
namespace Ext154

open Set Filter Topology

/-- Graph node EXT:gronwall (external:textbook#gronwall): if `f, a, k` are continuous on
`[0, T]`, `k ≥ 0`, `a` nondecreasing, and `f V ≤ a V + ∫₀^V k f` on `[0, T]`, then
`f V ≤ a V * exp (∫₀^V k)` on `[0, T]`. (Monotonicity of `a` is what makes the quoted form
`f ≤ a exp(∫k)` true; no sign condition on `f` is needed.) -/
theorem extGronwall {f a k : ℝ → ℝ} {T : ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (ha : ContinuousOn a (Icc 0 T))
    (ha_mono : MonotoneOn a (Icc 0 T))
    (hk : ContinuousOn k (Icc 0 T)) (hk0 : ∀ t ∈ Icc 0 T, 0 ≤ k t)
    (h : ∀ V ∈ Icc 0 T, f V ≤ a V + ∫ s in (0:ℝ)..V, k s * f s) :
    ∀ V ∈ Icc 0 T, f V ≤ a V * Real.exp (∫ s in (0:ℝ)..V, k s) :=
  Ext.gronwall_integral_of_monotoneOn hf ha ha_mono hk hk0 h

/-- Graph node EXT:picard-lindelof (external:textbook#picard-lindelof), global linear part: a
linear ODE `y' = A(t) y + b(t)` with `A`, `b` continuous on `[t₀, t₁]` has, for every initial time
`τ ∈ [t₀, t₁]` and value `y₀`, a solution on all of `[t₀, t₁]` with `y τ = y₀`, and it is unique. -/
theorem extPicardLindelofLinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {b : ℝ → E} {t₀ t₁ : ℝ}
    (hA : ContinuousOn A (Icc t₀ t₁)) (hb : ContinuousOn b (Icc t₀ t₁))
    {τ : ℝ} (hτ : τ ∈ Icc t₀ t₁) (y₀ : E) :
    ∃ y : ℝ → E, (y τ = y₀ ∧
      ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt y (A t (y t) + b t) (Icc t₀ t₁) t) ∧
      ∀ z : ℝ → E, z τ = y₀ →
        (∀ t ∈ Icc t₀ t₁, HasDerivWithinAt z (A t (z t) + b t) (Icc t₀ t₁) t) →
        EqOn z y (Icc t₀ t₁) :=
  Ext.linearODE_existsUnique hA hb hτ y₀

/-- Graph node EXT:schwarz-peano (external:textbook#schwarz-peano): on an open `U ⊆ ℝ²`, if
`∂ₓf = fx`, `∂ᵧf = fy`, `∂ᵧ(∂ₓf) = fyx` exist on `U` and `fyx` is continuous at `p ∈ U`, then
`∂ₓ(∂ᵧf)` exists at `p` and equals `fyx p`. -/
theorem extSchwarzPeano {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f fx fy fyx : ℝ × ℝ → ℝ}
    (hfx : ∀ q ∈ U, HasDerivAt (fun x => f (x, q.2)) (fx q) q.1)
    (hfy : ∀ q ∈ U, HasDerivAt (fun y => f (q.1, y)) (fy q) q.2)
    (hfyx : ∀ q ∈ U, HasDerivAt (fun y => fx (q.1, y)) (fyx q) q.2)
    {p : ℝ × ℝ} (hp : p ∈ U) (hc : ContinuousAt fyx p) :
    HasDerivAt (fun x => fy (x, p.2)) (fyx p) p.1 :=
  Ext.schwarzPeano_open hU hfx hfy hfyx hp hc

end Ext154
end CriticalCollapse
