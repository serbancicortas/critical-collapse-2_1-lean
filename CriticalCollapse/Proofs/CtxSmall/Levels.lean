module

public import CriticalCollapse.Proofs.GC3.C3xGC3
public import CriticalCollapse.Proofs.Loc4.Leibniz

@[expose] public section

namespace CriticalCollapse.CtxSmall

open Set ZClass Loc4 Loc4b
open scoped ENNReal

/--: Z1 is the sum of the maximum weighted seminorms
of the second radius derivatives and the first lapse and scalar derivatives.
The fields are written in (rho,t), and the derivative sizes retain
infinite seminorms rather than replacing them by zero. -/
noncomputable def levelOneSize (α : ℝ) (D : Set (ℝ × ℝ))
    (X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) : ℝ≥0∞ :=
  c3xWeightedDerivativeSize 2 α D X.1 +
    c3xWeightedDerivativeSize 1 α D X.2.1 + c3xWeightedDerivativeSize 1 α D X.2.2

/--: Z2 is the sum of the maximum weighted seminorms
of third radius derivatives and second lapse and scalar derivatives.
The coordinate partials are within D. -/
noncomputable def levelTwoSize (α : ℝ) (D : Set (ℝ × ℝ))
    (X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) : ℝ≥0∞ :=
  c3xWeightedDerivativeSize 3 α D X.1 +
    c3xWeightedDerivativeSize 2 α D X.2.1 + c3xWeightedDerivativeSize 2 α D X.2.2

/-- Graph node CTX-L1, calculus ingredient:
each word of n within-domain partials of a C^(n+m) field is C^m. -/
theorem ctxL1_word_regular {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    (n m : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (n+m : ℕ) f D)
    (d : Fin n → Bool) :
    ContDiffOn ℝ m ((List.ofFn d).foldr (fun b g => pd D b g) f) D := by
  induction n generalizing f with
  | zero => simpa using hf
  | succ n ih =>
    rw [GC3.foldr_ofFn_succ]
    have hf' : ContDiffOn ℝ (n+m+1 : ℕ) f D := by
      simpa only [Nat.succ_eq_add_one, Nat.add_right_comm] using hf
    exact ih (GC3.pd_contDiffOn hD hf' _) (fun i => d i.castSucc)

/-- Graph node CTX-L1, compactness ingredient:
one spare classical derivative makes every top-order weighted seminorm finite.
This holds on all compact convex uniquely differentiable domains, without
smallness or global differentiability assumptions. -/
theorem ctxL1_derivativeSize_finite {D : Set (ℝ × ℝ)}
    (hD : UniqueDiffOn ℝ D) (hconv : Convex ℝ D) (hcpt : IsCompact D)
    {α : ℝ} (hα : α ≤ 1) (n : ℕ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (n+1 : ℕ) f D) : c3xWeightedDerivativeSize n α D f < ⊤ := by
  unfold c3xWeightedDerivativeSize
  apply lt_top_iff_ne_top.mpr
  apply iSup_ne_top
  intro d
  have hreg := ctxL1_word_regular hD n 1 hf d
  obtain ⟨L,hL⟩ := GC3.lipschitz_of_contDiffOn_one hD hconv hcpt hreg
  exact ((GC3.goodPred_z hcpt hα).lip _ L hL).ne

/-- Graph node CTX-L1: Z1 is automatically
finite for every member of U_J. This proves the node's explicit absence
of a finiteness premise, at every positive width and every alpha < 1. -/
theorem ctxL1_finite {Λ t₀ δ α : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hα : α < 1)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) : levelOneSize α (deltaJ t₀ δ) X < ⊤ := by
  have hfin := ctxL1_derivativeSize_finite (uniqueDiffOn_deltaJ t₀ hδ)
    (convex_deltaJ t₀ δ) (isCompact_deltaJ t₀ δ) hα.le
  exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨hfin 2 hX.1,hfin 1 hX.2.1⟩,
    hfin 1 hX.2.2.1⟩

end CriticalCollapse.CtxSmall
