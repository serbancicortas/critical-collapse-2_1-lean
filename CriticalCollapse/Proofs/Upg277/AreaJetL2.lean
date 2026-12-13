module

public import CriticalCollapse.Proofs.Upg277.AreaSobolevTransport

@[expose] public section
namespace CriticalCollapse.Upg277
open Set MeasureTheory

/-- Graph node H4-AREA: all jets through
order four are L2 for Lebesgue measure dr; C3 supplies the lower jets,
and the fourth jet is the single noncontinuous input. -/
theorem h4Area_all_jets_L2 {a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContDiffOn ℝ 3 f (Icc a b))
    (h4 : MemLp (iteratedDerivWithin 4 f (Icc a b)) 2 (volume.restrict (Icc a b))) :
    ∀ j : ℕ, j ≤ 4 → MemLp (iteratedDerivWithin j f (Icc a b)) 2
      (volume.restrict (Icc a b)) := by
  intro j hj
  by_cases he : j=4
  · simpa only [he] using h4
  · exact h4Area_memLp_of_continuousOn (hf.continuousOn_iteratedDerivWithin
      (by exact_mod_cast (show j ≤ 3 by omega)) (uniqueDiffOn_Icc hab))

end CriticalCollapse.Upg277
