module

public import CriticalCollapse.Proofs.Loc4Uc185.StripIn

@[expose] public section

namespace CriticalCollapse.Loc4UcFix189

open Set Flat Loc4Thm171
open scoped ENNReal

/-- Graph node LOC4-STRIPIN (specialized at L.565): for the strip datum
`F(t)=-c log(-t)` on `[-5/4,-1/4]` with `c² < 1`, `F` is classical `C⁴` on the interval
(within-interval derivatives), the source pointwise derivative bounds hold, the flat
`C⁴` norm is at most `1536|c|`, and `δ₄(1536)≤1`. Adds the `C⁴` regularity conjunct to the
landed `Loc4Uc185.loc4StripIn`; no hypothesis is added. -/
theorem loc4StripIn (c : ℝ) (hc : c ^ 2 < 1) :
    ContDiffOn ℝ 4 (Loc4Uc185.loc4StripDatum c) Loc4Uc185.stripInterval ∧
    (∀ t ∈ Loc4Uc185.stripInterval,
      |Loc4Uc185.loc4StripDatum c t| ≤ |c| * Real.log 4) ∧
    (∀ j : ℕ, 1 ≤ j → ∀ t ∈ Loc4Uc185.stripInterval,
      |iteratedDerivWithin j (Loc4Uc185.loc4StripDatum c) Loc4Uc185.stripInterval t| ≤
        |c| * ((j - 1).factorial : ℝ) * 4 ^ j) ∧
    (flatIntervalCmNorm (-(5 : ℝ) / 4) 1 4 (Loc4Uc185.loc4StripDatum c) : ℝ≥0∞).toReal ≤
      1536 * |c| ∧
    mainDelta4 1536 ≤ 1 := by
  have hneg : ∀ t ∈ Loc4Uc185.stripInterval, t < 0 := by
    intro t ht
    have h : Loc4Uc185.stripInterval = Icc (-(5 : ℝ) / 4) (-(1 : ℝ) / 4) := by
      ext t
      norm_num [Loc4Uc185.stripInterval]
    rw [h] at ht
    rcases ht with ⟨_, h2⟩
    linarith
  have hcd : ContDiffOn ℝ 4 (Loc4Uc185.loc4StripDatum c) Loc4Uc185.stripInterval := by
    intro t ht
    have hne : -t ≠ 0 := by have := hneg t ht; linarith
    have : ContDiffAt ℝ 4 (fun x : ℝ => -c * Real.log (-x)) t := by fun_prop (disch := exact hne)
    exact this.contDiffWithinAt
  obtain ⟨h1, h2, h3, h4⟩ := Loc4Uc185.loc4StripIn c hc
  exact ⟨hcd, h1, h2, h3, h4⟩

end CriticalCollapse.Loc4UcFix189
