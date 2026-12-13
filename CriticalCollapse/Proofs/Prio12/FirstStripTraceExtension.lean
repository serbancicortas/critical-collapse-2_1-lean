module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.Prio12
open Set Filter
open scoped Topology

/-- RR-64-A (B2), RR-64A-CLOSE §2.2. A closed first-strip trace can be
extended with its endpoint tangent to apply the approximate transport
construction on the untruncated negative-coordinate region. -/
theorem rr64A_extendTraceC1 {a b : ℝ} (hab : a < b) (hb : b < 0)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ 1 g (Ico a 0) ∧ EqOn g f (Icc a b) := by
  let df := derivWithin f (Icc a b)
  let l := fun t : ℝ => f b+df b*(t-b)
  let g := fun t => if t ≤ b then f t else l t
  let dg := fun t => if t ≤ b then df t else df b
  have heq : EqOn g f (Icc a b) := fun t ht => ite_eq_left ht.2
  have hl : ∀ t : ℝ, HasDerivAt l (df b) t := by
    intro t
    simpa only [l,mul_one,id_eq] using
      ((((hasDerivAt_id t).sub_const b).const_mul (df b)).const_add (f b))
  have heql : EqOn g l (Ici b) := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht
    · simp [g,l]
    · exact ite_eq_right ht.not_ge
  have hdcl : ContinuousOn df (Icc a b) :=
    (hf.continuousOn_fderivWithin (uniqueDiffOn_Icc hab) le_rfl).clm_apply continuousOn_const
  have hcl : ContinuousOn dg (Icc a b) := hdcl.congr (fun t ht => ite_eq_left ht.2)
  have hcr : ContinuousOn dg (Ici b) := (continuousOn_const : ContinuousOn (fun _ : ℝ => df b) _).congr (by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht
    · simp [dg]
    · exact ite_eq_right ht.not_ge)
  have hsplit : Icc a b ∪ Ico b 0 = Ico a 0 := by
    ext t
    simp only [mem_union, mem_Icc, mem_Ico]
    constructor
    · rintro (⟨hat,hbt⟩ | ⟨hat,hbt⟩)
      · exact ⟨hat,hbt.trans_lt hb⟩
      · exact ⟨hab.le.trans hat,hbt⟩
    · intro ht
      rcases le_or_gt t b with h | h
      · exact Or.inl ⟨ht.1,h⟩
      · exact Or.inr ⟨h.le,ht.2⟩
  have hcont : ContinuousOn dg (Ico a 0) := by
    apply ((continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Ici).mpr ⟨hcl,hcr⟩).mono
    intro t ht
    rw [← hsplit] at ht
    exact ht.imp id (fun hs => hs.1)
  have hder : ∀ t ∈ Ico a 0, HasDerivWithinAt g (dg t) (Ico a 0) t := by
    intro t ht
    rcases lt_trichotomy t b with hlt | he | hgt
    · have hmem : Icc a b ∈ 𝓝[Ico a 0] t := by
        rw [mem_nhdsWithin]
        exact ⟨Iio b,isOpen_Iio,hlt,fun s hs => ⟨hs.2.1,hs.1.le⟩⟩
      have hh := ((hf.differentiableOn one_ne_zero) t ⟨ht.1,hlt.le⟩).hasDerivWithinAt
      have hd := (hh.congr heq (heq ⟨ht.1,hlt.le⟩)).mono_of_mem_nhdsWithin hmem
      simpa only [dg,ite_eq_left hlt.le,df] using hd
    · subst t
      have hh := ((hf.differentiableOn one_ne_zero) b ⟨hab.le,le_rfl⟩).hasDerivWithinAt
      have hleft := hh.congr heq (heq ⟨hab.le,le_rfl⟩)
      have hright := ((hl b).hasDerivWithinAt (s := Ici b)).congr heql (heql le_rfl)
      have hlr := hleft.union (hright.mono (show Ico b 0 ⊆ Ici b from fun s hs => hs.1))
      simpa only [hsplit,dg,ite_eq_left le_rfl,df] using hlr
    · have hmem : Ici b ∈ 𝓝[Ico a 0] t := nhdsWithin_le_nhds (Ici_mem_nhds hgt)
      have hh := ((hl t).hasDerivWithinAt (s := Ici b)).congr heql (heql hgt.le)
      simpa only [dg,ite_eq_right hgt.not_ge] using hh.mono_of_mem_nhdsWithin hmem
  refine ⟨g,?_,heq⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
    contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ico a 0)]
  refine ⟨fun t ht => (hder t ht).differentiableWithinAt,by simp,?_⟩
  rw [contDiffOn_zero]
  exact hcont.congr (fun t ht => (hder t ht).derivWithin (uniqueDiffOn_Ico a 0 t ht))

end CriticalCollapse.Prio12
