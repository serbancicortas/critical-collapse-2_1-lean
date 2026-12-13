module

public import CriticalCollapse.Proofs.Upg277.AreaSobolevTransport

@[expose] public section
namespace CriticalCollapse.Upg277
open Set MeasureTheory intervalIntegral

/-- Graph node H4-AREA,: an AC within-domain jet has
its next within-derivative as weak derivative on the interval. Compactly
supported tests are represented by C1 tests vanishing at both endpoints. -/
theorem h4Area_weak_jet_of_ac {a b : ℝ} {f : ℝ → ℝ} {j : ℕ}
    (hab : a ≤ b)
    (hac : AbsolutelyContinuousOnInterval (iteratedDerivWithin j f (Icc a b)) a b) :
    ∀ ψ : ℝ → ℝ, ContDiffOn ℝ 1 ψ (Icc a b) → ψ a=0 → ψ b=0 →
      (∫ x in a..b, iteratedDerivWithin j f (Icc a b) x*derivWithin ψ (Icc a b) x) =
        -(∫ x in a..b, iteratedDerivWithin (j+1) f (Icc a b) x*ψ x) := by
  intro ψ hψ hψa hψb
  have hψac : AbsolutelyContinuousOnInterval ψ a b :=
    (show ContDiffOn ℝ 1 ψ (uIcc a b) by rwa [uIcc_of_le hab]).absolutelyContinuousOnInterval
  have hparts := hac.integral_mul_deriv_eq_deriv_mul hψac
  have hleft : (∫ x in a..b, iteratedDerivWithin j f (Icc a b) x*derivWithin ψ (Icc a b) x) =
      ∫ x in a..b, iteratedDerivWithin j f (Icc a b) x*deriv ψ x := by
    apply integral_congr_uIoo
    intro x hx
    rw [uIoo_of_le hab] at hx
    change iteratedDerivWithin j f (Icc a b) x*derivWithin ψ (Icc a b) x =
      iteratedDerivWithin j f (Icc a b) x*deriv ψ x
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
  have hright : (∫ x in a..b, deriv (iteratedDerivWithin j f (Icc a b)) x*ψ x) =
      ∫ x in a..b, iteratedDerivWithin (j+1) f (Icc a b) x*ψ x := by
    apply integral_congr_uIoo
    intro x hx
    rw [uIoo_of_le hab] at hx
    change deriv (iteratedDerivWithin j f (Icc a b)) x*ψ x =
      iteratedDerivWithin (j+1) f (Icc a b) x*ψ x
    rw [iteratedDerivWithin_succ,derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
  rw [hleft,← hright]
  simpa only [hψa,hψb,mul_zero,sub_zero,zero_sub] using hparts

/-- Graph node H4-AREA, all weak derivative identities through order four follow
from within-domain C3 and absolute continuity of the third jet. -/
theorem h4Area_weak_H4_of_ac {a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContDiffOn ℝ 3 f (Icc a b))
    (hac : AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 f (Icc a b)) a b) :
    ∀ j : ℕ, j < 4 → ∀ ψ : ℝ → ℝ, ContDiffOn ℝ 1 ψ (Icc a b) → ψ a=0 → ψ b=0 →
      (∫ x in a..b, iteratedDerivWithin j f (Icc a b) x*derivWithin ψ (Icc a b) x) =
        -(∫ x in a..b, iteratedDerivWithin (j+1) f (Icc a b) x*ψ x) := by
  intro j hj
  apply h4Area_weak_jet_of_ac hab.le
  by_cases he : j=3
  · simpa only [he] using hac
  · have hc : ContDiffOn ℝ 1 (iteratedDerivWithin j f (Icc a b)) (Icc a b) :=
      ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin (uniqueDiffOn_Icc hab)).mp
        (hf.of_le (by exact_mod_cast (show j+1 ≤ 3 by omega)))).2
    exact (show ContDiffOn ℝ 1 (iteratedDerivWithin j f (Icc a b)) (uIcc a b) by
      simpa only [uIcc_of_le hab.le] using hc).absolutelyContinuousOnInterval

end CriticalCollapse.Upg277
