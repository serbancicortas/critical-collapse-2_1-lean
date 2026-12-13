module

public import CriticalCollapse.Proofs.Rii283.SliceIntegrals

@[expose] public section

namespace CriticalCollapse.Rii283.Xi

open Set MeasureTheory

/-- Graph node P:bound-on-j-lemma (arXiv v1 L.1641–1643, L.1595–1596): integrating the
pointwise I bound gives the exact double-integral majorant for J. This elementary
step uses continuity only on the actual closed horizontal interval. -/
lemma boundOnJ_integral_majorant {α CI u b : ℝ} {I B : ℝ → ℝ}
    (hα : α < 2) (hCI : 0 ≤ CI) (hub : u ≤ b) (hb : b < 0)
    (hI : ContinuousOn I (Icc u b)) (hB : ContinuousOn B (Icc u b))
    (hbound : ∀ t ∈ Icc u b, |I t| ≤ CI * (|t| ^ (1 - α) + B t)) :
    |∫ t in b..u, -I t| ≤
      CI * (|u| ^ (2 - α) / (2 - α) + ∫ t in u..b, B t) := by
  have hk : ContinuousOn (fun t : ℝ => |t| ^ (1 - α)) (Icc u b) :=
    continuous_abs.continuousOn.rpow_const
      (fun t ht => Or.inl (abs_ne_zero.mpr (ht.2.trans_lt hb).ne))
  have hi := hI.intervalIntegrable_of_Icc (μ := volume) hub
  have hkI := hk.intervalIntegrable_of_Icc (μ := volume) hub
  have hBI := hB.intervalIntegrable_of_Icc (μ := volume) hub
  have hmono := intervalIntegral.integral_mono_on hub hi.abs
    ((hkI.add hBI).const_mul CI) hbound
  have hpower : (∫ t in u..b, |t| ^ (1 - α)) ≤ |u| ^ (2 - α) / (2 - α) := by
    simpa only [show -(α - 1) = 1 - α by ring, show 1 - (α - 1) = 2 - α by ring] using
      Rii283.negative_power_integral_le (q := α - 1) (by linarith) hub hb
  have hEq : (∫ t in b..u, -I t) = ∫ t in u..b, I t := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm b u]
  rw [hEq]
  calc
    |∫ t in u..b, I t| ≤ ∫ t in u..b, |I t| := intervalIntegral.abs_integral_le_integral_abs hub
    _ ≤ ∫ t in u..b, CI * (|t| ^ (1 - α) + B t) := hmono
    _ = CI * ((∫ t in u..b, |t| ^ (1 - α)) + ∫ t in u..b, B t) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hkI hBI]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hpower le_rfl) hCI

/-- Graph node P:bound-on-j-lemma (arXiv v1 L.1654–1664): closing the J estimate from
the bulk majorant is an algebraic consequence of its power bound. This helper leaves
the bulk-phi-product predecessor explicit. -/
lemma boundOnJ_of_bulk_bound {α CI CB u b : ℝ} {I B : ℝ → ℝ}
    (hα : α < 2) (hCI : 0 ≤ CI) (hub : u ≤ b) (hb : b < 0)
    (hI : ContinuousOn I (Icc u b)) (hB : ContinuousOn B (Icc u b))
    (hbound : ∀ t ∈ Icc u b, |I t| ≤ CI * (|t| ^ (1 - α) + B t))
    (hbulk : (∫ t in u..b, B t) ≤ CB * |u| ^ (2 - α)) :
    |∫ t in b..u, -I t| ≤ CI * ((2 - α)⁻¹ + CB) * |u| ^ (2 - α) := by
  calc
    _ ≤ CI * (|u| ^ (2 - α) / (2 - α) + ∫ t in u..b, B t) :=
      boundOnJ_integral_majorant hα hCI hub hb hI hB hbound
    _ ≤ CI * (|u| ^ (2 - α) / (2 - α) + CB * |u| ^ (2 - α)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hbulk) hCI
    _ = _ := by ring

end CriticalCollapse.Rii283.Xi
