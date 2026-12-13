module

public import CriticalCollapse.Proofs.Upg277.WeakPasting
public import CriticalCollapse.Proofs.Cxo269.AreaInverse

@[expose] public section
namespace CriticalCollapse.Upg277
open Set MeasureTheory intervalIntegral
open scoped ENNReal

/-- Graph node H4-AREA, positive radius-chart substitution
: a C1 increasing chart with positive slope
preserves interval integrability under composition. Its inverse
Jacobian is continuous on the fixed compact interval, so no uniform
epsilon-independent bound is required or asserted. -/
theorem h4Area_integrable_comp_of_pos_deriv {a b : ℝ} {g F : ℝ → ℝ}
    (hab : a < b) (hg : ContDiffOn ℝ 1 g (Icc a b))
    (hpos : ∀ x ∈ Icc a b, 0 < derivWithin g (Icc a b) x)
    (hF : IntegrableOn F (Icc (g a) (g b))) :
    IntegrableOn (F ∘ g) (Icc a b) := by
  let I := Icc a b
  let g' := derivWithin g I
  have hI := uniqueDiffOn_Icc hab
  have hdif := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
    (show I.Nontrivial from ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩) hg (by norm_num) hpos
  have hgab : g a < g b := hdif.strictMonoOn ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab
  have hder : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt g (g' x) x := by
    intro x hx
    rw [min_eq_left hab.le,max_eq_right hab.le] at hx
    exact ((hg.differentiableOn (by norm_num)) x ⟨hx.1.le,hx.2.le⟩).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)
  have hnonneg : ∀ x ∈ Ioo (min a b) (max a b), 0 ≤ g' x := by
    intro x hx
    rw [min_eq_left hab.le,max_eq_right hab.le] at hx
    exact (hpos x ⟨hx.1.le,hx.2.le⟩).le
  have hprod : IntervalIntegrable (fun x => (F ∘ g) x*g' x) volume a b :=
    (integrable_comp_mul_deriv_iff_of_deriv_nonneg
      (by simpa only [uIcc_of_le hab.le] using hg.continuousOn) hder hnonneg).mpr
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hgab.le).mpr hF)
  have hOn : IntegrableOn (fun x => (F ∘ g) x*g' x) I :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp hprod
  have hcont : ContinuousOn (fun x => (g' x)⁻¹) I :=
    (hg.derivWithin hI (show (0:WithTop ℕ∞)+1 ≤ 1 by norm_num)).continuousOn.inv₀
      (fun x hx => (hpos x hx).ne')
  apply (hOn.mul_continuousOn hcont isCompact_Icc).congr_fun _ measurableSet_Icc
  intro x hx
  change ((F ∘ g) x*g' x)*(g' x)⁻¹=(F ∘ g) x
  rw [mul_assoc,mul_inv_cancel₀ (hpos x hx).ne',mul_one]

/-- Graph node H4-AREA, sharp Lp coordinate transport
(266–272): the physical fourth jet's L1 and Lp
properties pass through a fixed positive C1 area-radius inverse. This
includes the source range 0<p<23/9, and derives target measurability
internally from the L1 substitution. -/
theorem h4Area_memLp_comp_of_pos_deriv {a b p : ℝ} {g F : ℝ → ℝ}
    (hab : a < b) (hg : ContDiffOn ℝ 1 g (Icc a b))
    (hpos : ∀ x ∈ Icc a b, 0 < derivWithin g (Icc a b) x)
    (hp : 0 < p) (hF1 : IntegrableOn F (Icc (g a) (g b)))
    (hFp : MemLp F (ENNReal.ofReal p) (volume.restrict (Icc (g a) (g b)))) :
    MemLp (F ∘ g) (ENNReal.ofReal p) (volume.restrict (Icc a b)) := by
  have hi := h4Area_integrable_comp_of_pos_deriv hab hg hpos hF1
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hnorm := hFp.norm_rpow_div (ENNReal.ofReal p)
  rw [ENNReal.div_self hp0 ENNReal.ofReal_ne_top,memLp_one_iff_integrable] at hnorm
  have hcomp := h4Area_integrable_comp_of_pos_deriv hab hg hpos hnorm
  apply (memLp_norm_rpow_iff hi.aestronglyMeasurable hp0 ENNReal.ofReal_ne_top).mp
  rw [ENNReal.div_self hp0 ENNReal.ofReal_ne_top,memLp_one_iff_integrable]
  exact hcomp

end CriticalCollapse.Upg277
