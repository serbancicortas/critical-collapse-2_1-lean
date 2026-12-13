module

public import CriticalCollapse.Proofs.Upg277.SingularLp

@[expose] public section
namespace CriticalCollapse.Upg277
open Set MeasureTheory intervalIntegral
open scoped ENNReal

/-- Graph nodes H4-GLUE and H4-AREA, passage through zero
: a continuous matched third jet with an
integrable fourth jet off zero is absolutely continuous on the whole
closed interval. The integral representation is proved on each side. -/
theorem h4Glue_absolutelyContinuous_of_integrable {a b : ℝ} {g g' : ℝ → ℝ}
    (ha : a < 0) (hb : 0 < b) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ≠ 0 → HasDerivAt g (g' x) x)
    (hi : IntegrableOn g' (Icc a b)) : AbsolutelyContinuousOnInterval g a b := by
  have hab : a ≤ b := (ha.trans hb).le
  have hint : IntervalIntegrable g' volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hi
  have hsub {c d : ℝ} (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) :
      uIcc c d ⊆ uIcc a b := by
    rw [uIcc_of_le hab]
    rcases le_total c d with h | h
    · rw [uIcc_of_le h]
      exact Icc_subset_Icc hc.1 hd.2
    · rw [uIcc_of_ge h]
      exact Icc_subset_Icc hd.1 hc.2
  have hzero : (0:ℝ) ∈ Icc a b := ⟨ha.le,hb.le⟩
  have heq : EqOn (fun x => g 0+∫ t in 0..x, g' t) g (uIcc a b) := by
    intro x hx
    change g 0+(∫ t in 0..x, g' t)=g x
    rw [uIcc_of_le hab] at hx
    by_cases hx0 : 0 ≤ x
    · have hI := hint.mono_set (hsub hzero hx)
      have hf := integral_eq_sub_of_hasDerivAt_of_le hx0
        (hg.mono (Icc_subset_Icc ha.le hx.2))
        (fun t ht => hd t ⟨ha.trans ht.1,ht.2.trans_le hx.2⟩ ht.1.ne') hI
      linarith
    · have hx0' : x ≤ 0 := le_of_not_ge hx0
      have hI := hint.mono_set (hsub hx hzero)
      have hf := integral_eq_sub_of_hasDerivAt_of_le hx0'
        (hg.mono (Icc_subset_Icc hx.1 hb.le))
        (fun t ht => hd t ⟨hx.1.trans_lt ht.1,ht.2.trans hb⟩ ht.2.ne) hI
      rw [integral_symm]
      linarith
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => g 0) a b :=
    (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ => g 0) (uIcc a b)).absolutelyContinuousOnInterval
  exact (hc.add (hint.absolutelyContinuousOnInterval_intervalIntegral
    (by rw [uIcc_of_le hab]; exact hzero))).congr heq

/-- Graph nodes H4-GLUE and H4-AREA, n=4 Sobolev ingredient
: the source pointwise fourth-jet majorant
proves both absolute continuity of the matched third jet and its
fourth derivative in L2; no bound uniform in epsilon is used. -/
theorem h4Glue_ac_and_L2_of_fourth_bound {a b C : ℝ} {g g' : ℝ → ℝ}
    (ha : a < 0) (hb : 0 < b) (hC : 0 ≤ C) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ≠ 0 → HasDerivAt g (g' x) x)
    (hgm : AEStronglyMeasurable g' (volume.restrict (Icc a b)))
    (hbound : ∀ x ∈ Icc a b, x ≠ 0 → |g' x| ≤ C*(1+|x|^(-(9/23:ℝ)))) :
    AbsolutelyContinuousOnInterval g a b ∧ MemLp g' 2 (volume.restrict (Icc a b)) := by
  have hL1 := h4Glue_fourth_memLp_of_bound ha hb (by norm_num : (0:ℝ) < 1)
    (by norm_num : (1:ℝ) < 23/9) hC hgm hbound
  have hL2 := h4Glue_fourth_memLp_of_bound ha hb (by norm_num : (0:ℝ) < 2)
    (by norm_num : (2:ℝ) < 23/9) hC hgm hbound
  norm_num only [ENNReal.ofReal_one,ENNReal.ofReal_ofNat] at hL1 hL2
  exact ⟨h4Glue_absolutelyContinuous_of_integrable ha hb hg hd (memLp_one_iff_integrable.mp hL1),hL2⟩

end CriticalCollapse.Upg277
