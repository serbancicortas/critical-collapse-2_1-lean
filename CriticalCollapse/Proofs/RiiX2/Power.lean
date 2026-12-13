module

public import Mathlib
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace CriticalCollapse.RiiX2

open Set MeasureTheory

/-- Graph node L94-K (L1294-CLOSE §4 L.117–119): on a positive compact
interval a shifted negative power dominates x^e. The free positive shift
also covers e=-1 and avoids its logarithmic primitive. -/
theorem l94K_powerPointwise {e κ x X : ℝ}
    (hx : 0 < x) (hxX : x ≤ X) (hp : 0 ≤ e + 1 + κ) :
    x ^ e ≤ X ^ (e + 1 + κ) * x ^ (-1 - κ) := by
  calc
    x ^ e = x ^ (e + 1 + κ) * x ^ (-1 - κ) := by
      rw [← Real.rpow_add hx]
      congr 1
      ring
    _ ≤ X ^ (e + 1 + κ) * x ^ (-1 - κ) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.le hxX hp)
        (Real.rpow_nonneg hx.le _)

/-- Graph node L94-K (L1294-CLOSE §4 L.117–119): the weighted inner
integral estimate, valid for every real e, including e=-1. -/
theorem l94K_innerPower {e κ l X : ℝ}
    (hκ : 0 < κ) (hp : 0 ≤ e + 1 + κ) (hl : 0 < l) (hlX : l ≤ X) :
    (∫ x in l..X, x ^ e) ≤ X ^ (e + 1 + κ) * l ^ (-κ) / κ := by
  have hX : 0 < X := hl.trans_le hlX
  have hn : (0 : ℝ) ∉ uIcc l X := by
    rw [uIcc_of_le hlX]
    exact fun h => (not_le_of_gt hl) h.1
  have hi : IntervalIntegrable (fun x : ℝ => x ^ e) volume l X :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr hn)
  have hj : IntervalIntegrable (fun x : ℝ => x ^ (-1 - κ)) volume l X :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr hn)
  calc
    (∫ x in l..X, x ^ e) ≤
        ∫ x in l..X, X ^ (e + 1 + κ) * x ^ (-1 - κ) := by
      apply intervalIntegral.integral_mono_on hlX hi (hj.const_mul _)
      intro x hx
      exact l94K_powerPointwise (hl.trans_le hx.1) hx.2 hp
    _ = X ^ (e + 1 + κ) * ((l ^ (-κ) - X ^ (-κ)) / κ) := by
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inr ⟨by linarith, hn⟩)]
      congr 1
      rw [show -1 - κ + 1 = -κ by ring]
      field_simp
      ring
    _ ≤ X ^ (e + 1 + κ) * l ^ (-κ) / κ := by
      have h1 := Real.rpow_nonneg hX.le (e + 1 + κ)
      have h2 := Real.rpow_nonneg hX.le (-κ)
      apply (le_div_iff₀ hκ).2
      rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hκ)]
      nlinarith

/-- Graph node L94-K (L1294-CLOSE §4): the exponent conditions allow a
strictly positive weight with an integrable outer majorant. The parameter
p=1 gives (i); p=2 gives the square-root estimate (ii). -/
theorem l94K_chooseWeight {β b e p : ℝ}
    (hβ : 0 < β) (hb : -1 < b) (hp : 0 < p)
    (hE : 0 < e + 1 + p * β * (b + 1)) :
    ∃ κ : ℝ, 0 < κ ∧ 0 < e + 1 + κ ∧ κ < p * β * (b + 1) := by
  have hB : 0 < p * β * (b + 1) := mul_pos (mul_pos hp hβ) (by linarith)
  refine ⟨(max 0 (-(e + 1)) + p * β * (b + 1)) / 2, ?_, ?_, ?_⟩
  · have := le_max_left 0 (-(e + 1))
    linarith
  · have := le_max_right 0 (-(e + 1))
    have : max 0 (-(e + 1)) < p * β * (b + 1) :=
      max_lt hB (by linarith)
    linarith
  · have : max 0 (-(e + 1)) < p * β * (b + 1) :=
      max_lt hB (by linarith)
    linarith

end CriticalCollapse.RiiX2
