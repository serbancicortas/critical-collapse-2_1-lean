module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

@[expose] public section

namespace CriticalCollapse.BondiConv2

open Set
open scoped ContDiff

/-- Graph node P:bondi-difference-formula (arXiv v1 L.959–962), analytic FTC step.
The radial derivatives retain their original domain `J`, including at its boundary. -/
theorem radialIntegral_eq_sub {f : ℝ → ℝ} {J : Set ℝ} {a b : ℝ}
    (hJ : UniqueDiffOn ℝ J) (hf : ContDiffOn ℝ 3 f J)
    (hab : uIcc a b ⊆ J) (i : ℕ) (hi : i ≤ 2) :
    (∫ x in a..b, iteratedDerivWithin (i + 1) f J x) =
      iteratedDerivWithin i f J b - iteratedDerivWithin i f J a := by
  have hsmall : (i + 1 : ℕ) ≤ (3 : ℕ∞ω) := by exact_mod_cast (by omega : i + 1 ≤ 3)
  have hless : (i : ℕ∞ω) < 3 := by exact_mod_cast (by omega : i < 3)
  have hc := (hf.continuousOn_iteratedDerivWithin (m := i) (le_of_lt hless) hJ).mono hab
  have hc' := (hf.continuousOn_iteratedDerivWithin hsmall hJ).mono hab
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right hc _ hc'.intervalIntegrable
  intro x hx
  have hxJ : x ∈ J := hab ⟨hx.1.le, hx.2.le⟩
  have hd := (hf.differentiableOn_iteratedDerivWithin hless hJ x hxJ).hasDerivWithinAt
  have hnhds : J ∈ nhds x := Filter.mem_of_superset (Icc_mem_nhds hx.1 hx.2) hab
  have hd' : HasDerivAt (iteratedDerivWithin i f J)
      (iteratedDerivWithin (i + 1) f J x) x := by
    rw [iteratedDerivWithin_succ]
    exact hd.hasDerivAt hnhds
  exact hd'.hasDerivWithinAt

/-- Graph node P:bondi-difference-formula (arXiv v1 L.959–962).
At fixed `u`, `J` and `Jε` are the two source radial domains. The actual segment
between the chart radii lies in both domains. Only the epsilon profile needs
regularity for this identity; the background derivative cancels algebraically. -/
theorem bondiDifferenceFormula (F Fε r rε : ℝ × ℝ → ℝ)
    (u v : ℝ) (J Jε : Set ℝ) (hJε : UniqueDiffOn ℝ Jε)
    (hFε : ContDiffOn ℝ 3 (fun ρ => Fε (u, ρ)) Jε)
    (hsegment : uIcc (rε (u, v)) (r (u, v)) ⊆ J ∩ Jε)
    (i : ℕ) (hi : i ≤ 2) :
    iteratedDerivWithin i (fun ρ => Fε (u, ρ)) Jε (r (u, v)) -
        iteratedDerivWithin i (fun ρ => F (u, ρ)) J (r (u, v)) =
      (iteratedDerivWithin i (fun ρ => Fε (u, ρ)) Jε (rε (u, v)) -
        iteratedDerivWithin i (fun ρ => F (u, ρ)) J (r (u, v))) +
      ∫ ρ in rε (u, v)..r (u, v),
        iteratedDerivWithin (i + 1) (fun ρ => Fε (u, ρ)) Jε ρ := by
  rw [radialIntegral_eq_sub hJε hFε (fun x hx => (hsegment hx).2) i hi]
  ring

/-- Graph node P:bondi-difference-formula (arXiv v1 L.959–962), closed radial
interval export. No nondegeneracy premise is needed: coincident chart radii
give the identity directly, and otherwise segment membership proves the
epsilon radial interval is nondegenerate. -/
theorem bondiDifferenceFormulaIcc (F Fε r rε : ℝ × ℝ → ℝ)
    (u v : ℝ) (J : Set ℝ) (c d : ℝ)
    (hFε : ContDiffOn ℝ 3 (fun ρ => Fε (u, ρ)) (Icc c d))
    (hsegment : uIcc (rε (u, v)) (r (u, v)) ⊆ J ∩ Icc c d)
    (i : ℕ) (hi : i ≤ 2) :
    iteratedDerivWithin i (fun ρ => Fε (u, ρ)) (Icc c d) (r (u, v)) -
        iteratedDerivWithin i (fun ρ => F (u, ρ)) J (r (u, v)) =
      (iteratedDerivWithin i (fun ρ => Fε (u, ρ)) (Icc c d) (rε (u, v)) -
        iteratedDerivWithin i (fun ρ => F (u, ρ)) J (r (u, v))) +
      ∫ ρ in rε (u, v)..r (u, v),
        iteratedDerivWithin (i + 1) (fun ρ => Fε (u, ρ)) (Icc c d) ρ := by
  by_cases he : rε (u, v) = r (u, v)
  · simp only [he, intervalIntegral.integral_same, add_zero]
  have hcd : c < d := by
    by_contra hn
    have ha : rε (u, v) ∈ Icc c d := (hsegment left_mem_uIcc).2
    have hb : r (u, v) ∈ Icc c d := (hsegment right_mem_uIcc).2
    exact he (by grind)
  exact bondiDifferenceFormula F Fε r rε u v J (Icc c d)
    (uniqueDiffOn_Icc hcd) hFε hsegment i hi

end CriticalCollapse.BondiConv2
