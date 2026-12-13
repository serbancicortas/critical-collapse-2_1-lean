module

public import Mathlib
public import CriticalCollapse.Model.PartialU
public import CriticalCollapse.Model.PartialV

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

/-- Source main-2026-12-04.tex L.2653: the second-strip coordinate rectangle. -/
def strip (uIn uEnd vEnd : ℝ) : Set (ℝ × ℝ) :=
  Icc uIn uEnd ×ˢ Icc vEnd 0

/-- Source main-2026-12-04.tex L.2668: the second-strip approximate scalar. -/
noncomputable def phiApprox (uEnd vEnd : ℝ) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  φ (p.1, vEnd) + Real.sqrt (|uEnd| / |p.1|) *
    (φ (uEnd, p.2) - φ (uEnd, vEnd))

/-- Source main-2026-12-04.tex L.2655: the normalized reciprocal approximate lapse. -/
noncomputable def invGammaApprox (Λ a uEnd : ℝ) (γ : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  |uEnd| ^ a / γ (uEnd, p.2) + |Λ| / (4 * (a + 2)) *
    (|p.1| ^ (a + 2) - |uEnd| ^ (a + 2))

/-- Source main-2026-12-04.tex L.2655: gamma obtained from its normalized reciprocal. -/
noncomputable def gammaApprox (Λ a uEnd : ℝ) (γ : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ := |p.1| ^ a / invGammaApprox Λ a uEnd γ p

/-- Source main-2026-12-04.tex L.2657: the approximate outgoing radius derivative.
The outgoing datum is the actual derivative, equal to the background datum by Def. 6.1. -/
noncomputable def radiusVApprox (Λ a uEnd : ℝ) (γ rV : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  rV (uEnd, p.2) * γ (uEnd, p.2) / gammaApprox Λ a uEnd γ p *
    (|p.1| ^ a / |uEnd| ^ a)

/-- Graph node RIIE2-Z, incoming tangential step:
a zero horizontal trace has zero frozen tangential partial, including both endpoints. -/
theorem horizontal_zero_partial {uIn uEnd v : ℝ} {D : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} (hu : uIn < uEnd)
    (hmap : ∀ u ∈ Icc uIn uEnd, (u, v) ∈ D)
    (hzero : ∀ u ∈ Icc uIn uEnd, f (u, v) = 0)
    {u : ℝ} (huI : u ∈ Icc uIn uEnd) : partialU D f (u, v) = 0 := by
  by_cases hf : DifferentiableWithinAt ℝ f D (u, v)
  · have ht : HasDerivWithinAt (fun t => f (t, v)) (partialU D f (u, v))
        (Icc uIn uEnd) u :=
      hf.hasFDerivWithinAt.comp_hasDerivWithinAt u
        (((hasDerivAt_id u).prodMk (hasDerivAt_const u v)).hasDerivWithinAt) hmap
    have hz : HasDerivWithinAt (fun t => f (t, v)) 0 (Icc uIn uEnd) u :=
      (hasDerivWithinAt_const u (Icc uIn uEnd) (0 : ℝ)).congr hzero (hzero u huI)
    exact (uniqueDiffOn_Icc hu u huI).eq_deriv _ ht hz
  · simp [partialU, fderivWithin_zero_of_not_differentiableWithinAt hf]

/-- Graph node RIIE2-Z, outgoing tangential step:
a zero vertical trace has zero frozen tangential partial, including both endpoints. -/
theorem vertical_zero_partial {a b u : ℝ} {D : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} (hab : a < b)
    (hmap : ∀ v ∈ Icc a b, (u, v) ∈ D)
    (hzero : ∀ v ∈ Icc a b, f (u, v) = 0)
    {v : ℝ} (hvI : v ∈ Icc a b) : partialV D f (u, v) = 0 := by
  by_cases hf : DifferentiableWithinAt ℝ f D (u, v)
  · have ht : HasDerivWithinAt (fun t => f (u, t)) (partialV D f (u, v))
        (Icc a b) v :=
      hf.hasFDerivWithinAt.comp_hasDerivWithinAt v
        (((hasDerivAt_const v u).prodMk (hasDerivAt_id v)).hasDerivWithinAt) hmap
    have hz : HasDerivWithinAt (fun t => f (u, t)) 0 (Icc a b) v :=
      (hasDerivWithinAt_const v (Icc a b) (0 : ℝ)).congr hzero (hzero v hvI)
    exact (uniqueDiffOn_Icc hab v hvI).eq_deriv _ ht hz
  · simp [partialV, fderivWithin_zero_of_not_differentiableWithinAt hf]

/-- Graph node RIIE2-Z (source L.2655–2668):
the scalar error and its tangential partials vanish on both closed edges;
gamma and the outgoing radius derivative agree on the outgoing edge, where
the normalized reciprocal-gamma and radius-derivative errors are exactly zero.
The source approximate fields are given by their explicit defining formulas. -/
theorem riiE2Z {uIn uEnd vEnd Λ a : ℝ} (φ γ rV : ℝ × ℝ → ℝ)
    (hu : uIn < uEnd) (huEnd : uEnd < 0) (hvEnd : vEnd < 0)
    (hγ : ∀ v ∈ Icc vEnd 0, 0 < γ (uEnd, v)) :
    (∀ u ∈ Icc uIn uEnd,
      φ (u, vEnd) - phiApprox uEnd vEnd φ (u, vEnd) = 0 ∧
      partialU (strip uIn uEnd vEnd) (fun p => φ p - phiApprox uEnd vEnd φ p)
        (u, vEnd) = 0) ∧
    (∀ v ∈ Icc vEnd 0,
      φ (uEnd, v) - phiApprox uEnd vEnd φ (uEnd, v) = 0 ∧
      partialV (strip uIn uEnd vEnd) (fun p => φ p - phiApprox uEnd vEnd φ p)
        (uEnd, v) = 0 ∧
      gammaApprox Λ a uEnd γ (uEnd, v) = γ (uEnd, v) ∧
      radiusVApprox Λ a uEnd γ rV (uEnd, v) = rV (uEnd, v) ∧
      |uEnd| ^ a / γ (uEnd, v) - |uEnd| ^ a /
        gammaApprox Λ a uEnd γ (uEnd, v) = 0 ∧
      rV (uEnd, v) - radiusVApprox Λ a uEnd γ rV (uEnd, v) = 0) := by
  have hpow : 0 < |uEnd| ^ a := Real.rpow_pos_of_pos (abs_pos.mpr huEnd.ne) _
  have hU : ∀ u, φ (u, vEnd) - phiApprox uEnd vEnd φ (u, vEnd) = 0 := by
    intro u
    simp [phiApprox]
  have hV : ∀ v, φ (uEnd, v) - phiApprox uEnd vEnd φ (uEnd, v) = 0 := by
    intro v
    simp [phiApprox, div_self (abs_pos.mpr huEnd.ne).ne']
  constructor
  · intro u huI
    refine ⟨hU u, horizontal_zero_partial hu ?_ (fun t _ => hU t) huI⟩
    intro t ht
    exact ⟨ht, le_rfl, hvEnd.le⟩
  · intro v hvI
    have hg : gammaApprox Λ a uEnd γ (uEnd, v) = γ (uEnd, v) := by
      simp only [gammaApprox, invGammaApprox, sub_self, mul_zero, add_zero]
      exact div_div_cancel₀ hpow.ne'
    have hr : radiusVApprox Λ a uEnd γ rV (uEnd, v) = rV (uEnd, v) := by
      rw [radiusVApprox, hg, div_self hpow.ne', mul_one]
      exact mul_div_cancel_right₀ _ (hγ v hvI).ne'
    refine ⟨hV v, vertical_zero_partial hvEnd ?_ (fun t _ => hV t) hvI,
      hg, hr, by rw [hg]; ring, by rw [hr]; ring⟩
    intro t ht
    exact ⟨⟨hu.le, le_rfl⟩, ht⟩

end CriticalCollapse.RiiEps
