module

public import CriticalCollapse.Proofs.Upg277.AreaLpTransport

@[expose] public section
namespace CriticalCollapse.Upg277
open Set MeasureTheory intervalIntegral

/-- Graph node H4-AREA, absolute-continuity coordinate transport
: composition with a positive C1 interval
chart preserves absolute continuity. The proof uses the exact
change-of-variables formula and the integral representation, so no
pointwise chain rule on a null exceptional set is assumed. -/
theorem h4Area_ac_comp_of_pos_deriv {a b : ℝ} {g f : ℝ → ℝ}
    (hab : a < b) (hg : ContDiffOn ℝ 1 g (Icc a b))
    (hpos : ∀ x ∈ Icc a b, 0 < derivWithin g (Icc a b) x)
    (hf : AbsolutelyContinuousOnInterval f (g a) (g b)) :
    AbsolutelyContinuousOnInterval (f ∘ g) a b := by
  let I := Icc a b
  let g' := derivWithin g I
  let Q := fun x => deriv f (g x)*g' x
  have hI := uniqueDiffOn_Icc hab
  have hdif := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
    (show I.Nontrivial from ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩) hg (by norm_num) hpos
  have hgab : g a < g b := hdif.strictMonoOn ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab
  have hsource : IntegrableOn (deriv f) (Icc (g a) (g b)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hgab.le).mp hf.intervalIntegrable_deriv
  have hcomp := h4Area_integrable_comp_of_pos_deriv hab hg hpos hsource
  have hcont : ContinuousOn g' I :=
    (hg.derivWithin hI (show (0:WithTop ℕ∞)+1 ≤ 1 by norm_num)).continuousOn
  have hQi : IntervalIntegrable Q volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
      (hcomp.mul_continuousOn hcont isCompact_Icc)
  have he : EqOn (fun x => f (g a)+∫ t in a..x, Q t) (f ∘ g) (uIcc a b) := by
    intro x hx
    rw [uIcc_of_le hab.le] at hx
    by_cases hax : a=x
    · subst x
      simp
    have hax' : a < x := lt_of_le_of_ne hx.1 hax
    have hsub : Icc a x ⊆ I := Icc_subset_Icc le_rfl hx.2
    have hgc : ContinuousOn g (uIcc a x) := by
      rw [uIcc_of_le hax'.le]
      exact hg.continuousOn.mono hsub
    have hd : ∀ t ∈ Ioo (min a x) (max a x), HasDerivAt g (g' t) t := by
      intro t ht
      rw [min_eq_left hax'.le,max_eq_right hax'.le] at ht
      exact ((hg.differentiableOn (by norm_num)) t (hsub ⟨ht.1.le,ht.2.le⟩)).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds ht.1 (ht.2.trans_le hx.2))
    have hp : ∀ t ∈ Ioo (min a x) (max a x), 0 ≤ g' t := by
      intro t ht
      rw [min_eq_left hax'.le,max_eq_right hax'.le] at ht
      exact (hpos t (hsub ⟨ht.1.le,ht.2.le⟩)).le
    have hchange := integral_comp_mul_deriv_of_deriv_nonneg (g := deriv f) hgc hd hp
    have hgax : g a ≤ g x := hdif.strictMonoOn.monotoneOn ⟨le_rfl,hab.le⟩ hx hx.1
    have hgxb : g x ≤ g b := hdif.strictMonoOn.monotoneOn hx ⟨hab.le,le_rfl⟩ hx.2
    have hfac := hf.mono (by
      rw [uIcc_of_le hgax,uIcc_of_le hgab.le]
      exact Icc_subset_Icc le_rfl hgxb)
    change f (g a)+(∫ t in a..x, Q t)=f (g x)
    change (∫ t in a..x, Q t)=_ at hchange
    rw [hchange,hfac.integral_deriv_eq_sub]
    ring
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => f (g a)) a b :=
    (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ => f (g a)) (uIcc a b)).absolutelyContinuousOnInterval
  exact (hc.add (hQi.absolutelyContinuousOnInterval_intervalIntegral (by simp))).congr he

end CriticalCollapse.Upg277
