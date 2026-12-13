module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.Prio12
open Set Filter
open scoped Topology

private theorem tracePasteDerivative {a b : ℝ} (hab : a < b) (hb : b < 0)
    {f g df dg : ℝ → ℝ} (heq : f b = g b) (hdeq : df b = dg b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (df x) (Icc a b) x)
    (hg : ∀ x ∈ Ici b, HasDerivWithinAt g (dg x) (Ici b) x) :
    ∀ x ∈ Ico a 0, HasDerivWithinAt (fun t => if t ≤ b then f t else g t)
      (if x ≤ b then df x else dg x) (Ico a 0) x := by
  let F := fun t => if t ≤ b then f t else g t
  have hleft : EqOn F f (Icc a b) := fun x hx => ite_eq_left hx.2
  have hright : EqOn F g (Ici b) := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hx
    · simpa only [F,ite_eq_left le_rfl] using heq
    · exact ite_eq_right hx.not_ge
  have hsplit : Icc a b ∪ Ico b 0 = Ico a 0 := by
    ext x
    simp only [mem_union,mem_Icc,mem_Ico]
    constructor
    · rintro (⟨hax,hxb⟩ | ⟨hbx,hx0⟩)
      · exact ⟨hax,hxb.trans_lt hb⟩
      · exact ⟨hab.le.trans hbx,hx0⟩
    · intro hx
      rcases le_or_gt x b with h | h
      · exact Or.inl ⟨hx.1,h⟩
      · exact Or.inr ⟨h.le,hx.2⟩
  intro x hx
  rcases lt_trichotomy x b with h | he | h
  · have hm : Icc a b ∈ 𝓝[Ico a 0] x := by
      rw [mem_nhdsWithin]
      exact ⟨Iio b,isOpen_Iio,h,fun y hy => ⟨hy.2.1,hy.1.le⟩⟩
    have hx' : x ∈ Icc a b := ⟨hx.1,h.le⟩
    simpa only [ite_eq_left h.le] using
      ((hf x hx').congr hleft (hleft hx')).mono_of_mem_nhdsWithin hm
  · subst x
    have hx' : b ∈ Icc a b := ⟨hab.le,le_rfl⟩
    have hl := (hf b hx').congr hleft (hleft hx')
    have hr := (hg b le_rfl).congr hright (hright le_rfl)
    rw [← hdeq] at hr
    simpa only [ite_eq_left le_rfl,hsplit] using
      hl.union (hr.mono (show Ico b 0 ⊆ Ici b from fun y hy => hy.1))
  · have hm : Ici b ∈ 𝓝[Ico a 0] x := nhdsWithin_le_nhds (Ici_mem_nhds h)
    simpa only [ite_eq_right h.not_ge] using
      ((hg x h.le).congr hright (hright h.le)).mono_of_mem_nhdsWithin hm

/-- RR-64A-CLOSE §2.2. Extend a closed matching-curve scalar trace by
its endpoint quadratic to retain the two derivatives needed by the
first-strip approximate wave equation. -/
theorem rr64A_extendTraceC2 {a b : ℝ} (hab : a < b) (hb : b < 0)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ 2 g (Ico a 0) ∧ EqOn g f (Icc a b) := by
  let df := derivWithin f (Icc a b)
  let ddf := derivWithin df (Icc a b)
  let p := fun x : ℝ => f b+df b*(x-b)+(ddf b/2)*(x-b)^2
  let dp := fun x : ℝ => df b+ddf b*(x-b)
  let g := fun x => if x ≤ b then f x else p x
  let dg := fun x => if x ≤ b then df x else dp x
  let ddg := fun x => if x ≤ b then ddf x else ddf b
  have hU := uniqueDiffOn_Icc hab
  have hdf : ContDiffOn ℝ 1 df (Icc a b) :=
    (hf.fderivWithin hU (by norm_num)).clm_apply contDiffOn_const
  have hd (x : ℝ) (hx : x ∈ Icc a b) : HasDerivWithinAt f (df x) (Icc a b) x :=
    ((hf.differentiableOn (by norm_num)) x hx).hasDerivWithinAt
  have hdd (x : ℝ) (hx : x ∈ Icc a b) : HasDerivWithinAt df (ddf x) (Icc a b) x :=
    ((hdf.differentiableOn one_ne_zero) x hx).hasDerivWithinAt
  have hp (x : ℝ) : HasDerivAt p (dp x) x := by
    have hx := (hasDerivAt_id x).sub_const b
    convert ((hx.const_mul (df b)).const_add (f b)).add
      ((hx.pow 2).const_mul (ddf b/2)) using 1
    · ext y
      rfl
    · simp only [dp,id_eq,Nat.cast_ofNat,mul_one]
      ring
  have hdp (x : ℝ) : HasDerivAt dp (ddf b) x := by
    simpa only [dp,mul_one,id_eq] using
      (((hasDerivAt_id x).sub_const b).const_mul (ddf b)).const_add (df b)
  have hg : ∀ x ∈ Ico a 0, HasDerivWithinAt g (dg x) (Ico a 0) x :=
    tracePasteDerivative hab hb (by simp [p]) (by simp [dp]) hd
      (fun x _ => (hp x).hasDerivWithinAt)
  have hdg : ∀ x ∈ Ico a 0, HasDerivWithinAt dg (ddg x) (Ico a 0) x :=
    tracePasteDerivative hab hb (by simp [dp]) rfl hdd
      (fun x _ => (hdp x).hasDerivWithinAt)
  have hleftCont : ContinuousOn ddg (Icc a b) :=
    (show ContinuousOn ddf (Icc a b) from
      (hdf.continuousOn_fderivWithin hU le_rfl).clm_apply continuousOn_const).congr
      (fun x hx => ite_eq_left hx.2)
  have hrightCont : ContinuousOn ddg (Ici b) := by
    apply (continuousOn_const : ContinuousOn (fun _ : ℝ => ddf b) (Ici b)).congr
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hx
    · simp [ddg]
    · exact ite_eq_right hx.not_ge
  have hcont : ContinuousOn ddg (Ico a 0) :=
    ((continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Ici).mpr
      ⟨hleftCont,hrightCont⟩).mono
      (fun x hx => (le_or_gt x b).imp (fun h => ⟨hx.1,h⟩) le_of_lt)
  have hUnique := uniqueDiffOn_Ico a 0
  have hdgExt : ContDiffOn ℝ 1 dg (Ico a 0) := by
    rw [show (1 : WithTop ℕ∞) = 0+1 by norm_num,contDiffOn_succ_iff_derivWithin hUnique]
    exact ⟨fun x hx => (hdg x hx).differentiableWithinAt,by simp,
      contDiffOn_zero.mpr (hcont.congr fun x hx => (hdg x hx).derivWithin (hUnique x hx))⟩
  refine ⟨g,?_,fun x hx => ite_eq_left hx.2⟩
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiffOn_succ_iff_derivWithin hUnique]
  exact ⟨fun x hx => (hg x hx).differentiableWithinAt,by simp,
    hdgExt.congr fun x hx => (hg x hx).derivWithin (hUnique x hx)⟩

end CriticalCollapse.Prio12
