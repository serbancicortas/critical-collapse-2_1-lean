module

public import CriticalCollapse.Proofs.Loc4A.Average
public import CriticalCollapse.Proofs.Loc4A.Translate
public import CriticalCollapse.Proofs.Loc4A.Regularity
public import CriticalCollapse.Proofs.Loc4A.LengthDiagnostic

/-!
# LOC4-A and the valid clauses of FL-AB

The complete LOC4-A theorem is `loc4A`. For FL-AB, this module exports
inversion, uniqueness, arbitrary-order regularity on closed intervals, and
the local Holder statement. `flAb_no_uniform_length_bound` disproves the
unamended length-independent norm clause; no length cap is silently added.
-/

@[expose] public section

namespace CriticalCollapse.Flat

open Real Set MeasureTheory intervalIntegral CriticalCollapse.Abel YClass

/--: classical C^(2,alpha) on an interval based at
u0, transported to the landed vertex-zero Holder carrier by translation. -/
def FlatMemC2HolderAt (α u₀ ℓ : ℝ) (f : ℝ → ℝ) : Prop :=
  MemC2Holder α ℓ (fun σ => f (u₀ + σ))

/-- Graph node FL-AB (GT-13g L.463): arbitrary
finite-order regularity of the inverse at an arbitrary cone vertex. -/
theorem flAb_regular_translated {u₀ ℓ : ℝ} (hℓ : 0 < ℓ) {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Icc u₀ (u₀ + ℓ))) :
    ContDiffOn ℝ n (flatConeInverse u₀ ℓ f) (Icc u₀ (u₀ + ℓ)) := by
  have hshift : MapsTo (fun σ : ℝ => u₀ + σ) (Icc 0 ℓ) (Icc u₀ (u₀ + ℓ)) := by
    intro σ hσ
    constructor <;> linarith [hσ.1, hσ.2]
  have hf₀ := hf.comp (contDiff_const.add contDiff_id).contDiffOn hshift
  have hback : MapsTo (fun τ : ℝ => τ - u₀) (Icc u₀ (u₀ + ℓ)) (Icc 0 ℓ) := by
    intro τ hτ
    constructor <;> linarith [hτ.1, hτ.2]
  exact (flAb_regular hℓ hf₀).comp (contDiff_id.sub contDiff_const).contDiffOn hback

/-- Graph node FL-AB: the Holder clause
for an arbitrary cone vertex, on the node's stated local length regime. -/
theorem flAb_holder_translated {α u₀ ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) {f : ℝ → ℝ} (hf : FlatMemC2HolderAt α u₀ ℓ f) :
    FlatMemC2HolderAt (α - 1 / 2) u₀ ℓ (flatConeInverse u₀ ℓ f) := by
  simpa only [FlatMemC2HolderAt, flatConeInverse, add_sub_cancel_left] using
    flAb_holder hα hℓ hℓ1 hf

/-- Graph node FL-AB (L.450–463), the
inverse, uniqueness, and C^k to C^(k-1) regularity clauses, with both endpoints
included. The node's additional uniform norm assertion is separately refuted
by `flAb_no_uniform_length_bound`. -/
theorem flAb_regularInverse {u₀ ℓ : ℝ} (hℓ : 0 < ℓ) {k : ℕ} (hk : 3 ≤ k)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ k f (Icc u₀ (u₀ + ℓ))) :
    ContDiffOn ℝ (k - 1 : ℕ) (flatConeInverse u₀ ℓ f) (Icc u₀ (u₀ + ℓ)) ∧
    EqOn (flatCone u₀ (flatConeInverse u₀ ℓ f)) f (Icc u₀ (u₀ + ℓ)) ∧
    (∀ G : ℝ → ℝ, ContinuousOn G (Icc u₀ (u₀ + ℓ)) →
      EqOn (flatCone u₀ G) f (Icc u₀ (u₀ + ℓ)) →
      EqOn G (flatConeInverse u₀ ℓ f) (Icc u₀ (u₀ + ℓ))) := by
  have hn : k - 1 + 1 = k := by omega
  have hfn : ContDiffOn ℝ (k - 1 + 1 : ℕ) f (Icc u₀ (u₀ + ℓ)) := by
    rwa [hn]
  exact ⟨flAb_regular_translated hℓ hfn,
    (flAb_inversion_translated hℓ (hf.of_le (by exact_mod_cast (by omega : 1 ≤ k)))).2⟩

end CriticalCollapse.Flat
