module

public import CriticalCollapse.Proofs.Upg277.AreaThirdAC
public import CriticalCollapse.Proofs.Upg277.AreaFourthChain
public import CriticalCollapse.Proofs.Upg277.AreaFourthLp

@[expose] public section
namespace CriticalCollapse.Upg277
open Set MeasureTheory
open scoped ENNReal

/-- Graph node H4-AREA,: a matched physical C3 scalar
with AC third jet and physical fourth derivative in Lp retains these
properties in a positive C4 radius coordinate. The exceptional matching
point has at most one inverse image, whose nullity is proved internally.
All regularity and derivatives are within the displayed intervals. -/
theorem h4Area_sobolev_comp {a b c d p : ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hcd : c < d) (hp : 0 < p)
    (hf : ContDiffOn ℝ 3 f (Icc c d)) (hg : ContDiffOn ℝ 4 g (Icc a b))
    (hm : MapsTo g (Icc a b) (Icc c d))
    (hpos : ∀ x ∈ Icc a b, 0 < derivWithin g (Icc a b) x)
    (hfac : AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 f (Icc c d)) c d)
    (hd : ∀ t ∈ Icc c d, t ≠ 0 → HasDerivWithinAt
      (iteratedDerivWithin 3 f (Icc c d))
      (iteratedDerivWithin 4 f (Icc c d) t) (Icc c d) t)
    (hF1 : IntegrableOn (iteratedDerivWithin 4 f (Icc c d)) (Icc c d))
    (hFp : MemLp (iteratedDerivWithin 4 f (Icc c d)) (ENNReal.ofReal p)
      (volume.restrict (Icc c d))) :
    ContDiffOn ℝ 3 (f ∘ g) (Icc a b) ∧
    AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 (f ∘ g) (Icc a b)) a b ∧
    MemLp (iteratedDerivWithin 4 (f ∘ g) (Icc a b)) (ENNReal.ofReal p)
      (volume.restrict (Icc a b)) := by
  have hsub : Icc (g a) (g b) ⊆ Icc c d := Icc_subset_Icc (hm ⟨le_rfl,hab.le⟩).1 (hm ⟨hab.le,le_rfl⟩).2
  have hLp := h4Area_fourthChain_memLp hab hcd hp hf hg hm hpos
    (hF1.mono_set hsub) (hFp.mono_measure (Measure.restrict_mono hsub le_rfl))
  obtain ⟨hc,hac⟩ := h4Area_third_ac_comp hab hcd hf hg hm hpos hfac
  refine ⟨hc,hac,hLp.ae_eq ?_⟩
  have hmono := Model2.strictMonoOn_of_derivWithin_pos ordConnected_Icc hg.continuousOn hpos
  have hbad : {x | x ∈ Icc a b ∧ g x=0}.Subsingleton := by
    intro x hx y hy
    exact hmono.injOn hx.1 hy.1 (hx.2.trans hy.2.symm)
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (hbad.countable.ae_notMem volume)] with x hx hx0
  have hz : g x ≠ 0 := fun he => hx0 ⟨hx,he⟩
  have hder := h4Area_comp_third_hasDerivWithinAt hab hcd hf hg hm hx (hd _ (hm hx) hz)
  symm
  rw [iteratedDerivWithin_succ (n := 3) (f := f ∘ g) (s := Icc a b)]
  exact hder.derivWithin ((uniqueDiffOn_Icc hab) x hx)

/-- Graph node H4-AREA, wcc.tex L.593–601: the finite-interval weighted H4
integrals are finite once the actual fourth jet is L2 and the datum
is C3. The exact radial weight (1+r^2)^j r is used. -/
theorem h4Area_weighted_H4_integrable {R : ℝ} {f : ℝ → ℝ}
    (hR : 0 < R) (hf : ContDiffOn ℝ 3 f (Icc 0 R))
    (h4 : MemLp (iteratedDerivWithin 4 f (Icc 0 R)) 2 (volume.restrict (Icc 0 R))) :
    ∀ j : ℕ, j ≤ 4 → IntegrableOn
      (fun r => (1+r^2)^j*(iteratedDerivWithin j f (Icc 0 R) r)^2*r) (Icc 0 R) := by
  intro j hj
  have hs : IntegrableOn (fun r => (iteratedDerivWithin j f (Icc 0 R) r)^2) (Icc 0 R) := by
    by_cases he : j=4
    · subst j
      exact h4.integrable_sq
    · exact ((hf.continuousOn_iteratedDerivWithin (by exact_mod_cast (show j ≤ 3 by omega))
        (uniqueDiffOn_Icc hR)).pow 2).integrableOn_compact isCompact_Icc
  have hw : ContinuousOn (fun r : ℝ => (1+r^2)^j*r) (Icc 0 R) := by fun_prop
  apply (hs.mul_continuousOn hw isCompact_Icc).congr_fun _ measurableSet_Icc
  intro r _
  dsimp only
  ring

end CriticalCollapse.Upg277
