module

public import CriticalCollapse.Proofs.ExtOwnerC.QuotientContinuity

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set

/-- Graph node P5IMP-DCONT, lower outgoing-jet step of C1
: two vanishing jets and C1 regularity give a
qualitative uniform linear bound on the entire compact rectangle. -/
theorem vanishing_normal_linear_bound {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc a b ×ˢ Icc 0 T))
    (hf0 : ∀ u ∈ Icc a b, f (u,0) = 0)
    (hg0 : ∀ u ∈ Icc a b, partialV (Icc a b ×ˢ Icc 0 T) f (u,0) = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ Icc a b ×ˢ Icc 0 T, |f p| ≤ M*p.2 := by
  have hq := normal_vanishing_quotient_continuous hab hT hf hf0 hg0
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hq
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro p hp
  by_cases hp0 : p.2 = 0
  · have he : f p = 0 := by simpa only [← hp0] using hf0 p.1 hp.1
    simp [he,hp0]
  · have hpp : 0 < p.2 := lt_of_le_of_ne hp.2.1 (Ne.symm hp0)
    have hh : |f p/p.2| ≤ max C 0 := by
      simpa only [Real.norm_eq_abs] using (hC p hp).trans (le_max_left C 0)
    rw [abs_div,abs_of_pos hpp] at hh
    exact (div_le_iff₀ hpp).mp hh

/-- Graph node P5IMP-DCONT, continuous-weight step of C1
: division by any fixed epsilon power
and the prescribed u weight preserves continuity on a negative rectangle. -/
theorem quotient_weight_continuous {a b T ε χ s : ℝ} (hb : b < 0) (hε : 0 < ε)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (Icc a b ×ˢ Icc 0 T)) :
    ContinuousOn (fun p => f p/(ε^χ*|p.1|^s)) (Icc a b ×ˢ Icc 0 T) := by
  have hpow : ContinuousOn (fun p : ℝ × ℝ => |p.1|^s) (Icc a b ×ˢ Icc 0 T) :=
    continuousOn_fst.abs.rpow_const (fun p hp => Or.inl (abs_ne_zero.mpr (ne_of_lt (hp.1.2.trans_lt hb))))
  exact hf.div (continuousOn_const.mul hpow) (fun p hp =>
    mul_ne_zero (Real.rpow_pos_of_pos hε _).ne'
      (Real.rpow_pos_of_pos (abs_pos.mpr (ne_of_lt (hp.1.2.trans_lt hb))) _).ne')

end CriticalCollapse.ExtOwnerC
