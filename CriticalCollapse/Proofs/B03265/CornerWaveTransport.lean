module

public import CriticalCollapse.Proofs.B03265.CornerSecondTransport

@[expose] public section
namespace CriticalCollapse.B03265
open Set Ode4 Bnc04b Bnc04c Bnc04d Defs146

/-- Graph node BNC09-03, wave transport at order two: a C² field with C¹ mixed source has controlled pure second
jets from the bottom and right edges of a closed rectangle. This uses
Schwarz-Peano at the top regularity order, with no C³ premise. -/
theorem bnc0903_wave_second_bounds {u0 u1 v0 v1 A B : ℝ}
    (hu : u0 < u1) (hv : v0 < v1) {f F : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc u0 u1 ×ˢ Icc v0 v1))
    (hF : ContDiffOn ℝ 1 F (Icc u0 u1 ×ˢ Icc v0 v1))
    (heq : EqOn (partialU (Icc u0 u1 ×ˢ Icc v0 v1)
      (partialV (Icc u0 u1 ×ˢ Icc v0 v1) f)) F (Icc u0 u1 ×ˢ Icc v0 v1))
    (hB : 0 ≤ B)
    (hb : ∀ p ∈ Icc u0 u1 ×ˢ Icc v0 v1,
      |partialU (Icc u0 u1 ×ˢ Icc v0 v1) F p| ≤ B ∧
      |partialV (Icc u0 u1 ×ˢ Icc v0 v1) F p| ≤ B)
    (heU : ∀ u ∈ Icc u0 u1,
      |partialU (Icc u0 u1 ×ˢ Icc v0 v1)
        (partialU (Icc u0 u1 ×ˢ Icc v0 v1) f) (u,v0)| ≤ A)
    (heV : ∀ v ∈ Icc v0 v1,
      |partialV (Icc u0 u1 ×ˢ Icc v0 v1)
        (partialV (Icc u0 u1 ×ˢ Icc v0 v1) f) (u1,v)| ≤ A) :
    ∀ p ∈ Icc u0 u1 ×ˢ Icc v0 v1,
      |partialU (Icc u0 u1 ×ˢ Icc v0 v1)
        (partialU (Icc u0 u1 ×ˢ Icc v0 v1) f) p| ≤ A+(v1-v0)*B ∧
      |partialV (Icc u0 u1 ×ˢ Icc v0 v1)
        (partialV (Icc u0 u1 ×ˢ Icc v0 v1) f) p| ≤ A+(u1-u0)*B := by
  let D := Icc u0 u1 ×ˢ Icc v0 v1
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc hu).prod (uniqueDiffOn_Icc hv)
  have hcl : D ⊆ closure (interior D) :=
    (bn08_rectangle_calculus ordConnected_Icc ordConnected_Icc
      ⟨u0,⟨le_rfl,hu.le⟩,u1,⟨hu.le,le_rfl⟩,hu.ne⟩
      ⟨v0,⟨le_rfl,hv.le⟩,v1,⟨hv.le,le_rfl⟩,hv.ne⟩).2
  have hP := Calc.contDiffOn_partialU hD hf
  have hQ := Calc.contDiffOn_partialV hD hf
  have hbaseU : ∀ p ∈ D, HasDerivWithinAt (fun t => partialU D f (p.1,t)) (F p)
      (Icc v0 v1) p.2 := by
    intro p hp
    have hd := Calc.hasDerivWithinAt_slice_partialV hp.1 (hP.differentiableOn (by norm_num) p hp)
    rw [Calc.partialV_partialU_comm hD hcl hf hp,heq hp] at hd
    exact hd
  have hbaseV : ∀ p ∈ D, HasDerivWithinAt (fun t => partialV D f (t,p.2)) (F p)
      (Icc u0 u1) p.1 := by
    intro p hp
    have hd := Calc.hasDerivWithinAt_slice_partialU hp.2 (hQ.differentiableOn (by norm_num) p hp)
    rw [heq hp] at hd
    exact hd
  have hdU := GGGou2.pureU_mixed_derivative ordConnected_Icc ordConnected_Icc
    ⟨u0,⟨le_rfl,hu.le⟩,u1,⟨hu.le,le_rfl⟩,hu.ne⟩ hD 1 hf hF hbaseU
  have hdV := GGGou2.pureV_mixed_derivative ordConnected_Icc ordConnected_Icc
    ⟨v0,⟨le_rfl,hv.le⟩,v1,⟨hv.le,le_rfl⟩,hv.ne⟩ hD 1 hf hF hbaseV
  simp only [Function.iterate_succ_apply',Function.iterate_zero,id_eq] at hdU hdV
  intro p hp
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => partialU D (partialU D f) (p.1,t))
    (f' := fun t => partialU D F (p.1,t))
    (fun t ht => hdU (p.1,t) ⟨hp.1,ht⟩)
    (fun t ht => by simpa only [Real.norm_eq_abs] using (hb (p.1,t) ⟨hp.1,ht⟩).1)
    (convex_Icc v0 v1) (show v0 ∈ Icc v0 v1 from ⟨le_rfl,hv.le⟩) hp.2
  have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => partialV D (partialV D f) (t,p.2))
    (f' := fun t => partialV D F (t,p.2))
    (fun t ht => hdV (t,p.2) ⟨ht,hp.2⟩)
    (fun t ht => by simpa only [Real.norm_eq_abs] using (hb (t,p.2) ⟨ht,hp.2⟩).2)
    (convex_Icc u0 u1) hp.1 (show u1 ∈ Icc u0 u1 from ⟨hu.le,le_rfl⟩)
  simp only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hp.2.1),
    abs_of_nonneg (sub_nonneg.mpr hp.1.2)] at h1 h2
  constructor
  · have ht := abs_sub_le (partialU D (partialU D f) p)
      (partialU D (partialU D f) (p.1,v0)) 0
    simp only [sub_zero] at ht
    have he := heU p.1 hp.1
    nlinarith [mul_le_mul_of_nonneg_right hp.2.2 hB]
  · have ht := abs_sub_le (partialV D (partialV D f) p)
      (partialV D (partialV D f) (u1,p.2)) 0
    simp only [sub_zero] at ht
    have he := heV p.2 hp.2
    rw [abs_sub_comm] at h2
    nlinarith [mul_le_mul_of_nonneg_right hp.1.1 hB]

/-- Graph node BNC09-03, first geometric transport:
a bounded mixed derivative controls the first derivatives from the bottom
and right edges of every closed rectangle, with the source orientations. -/
theorem bnc0903_wave_first_bounds {u0 u1 v0 v1 A B : ℝ}
    (hu : u0 < u1) (hv : v0 < v1) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc u0 u1 ×ˢ Icc v0 v1)) (hB : 0 ≤ B)
    (hb : ∀ p ∈ Icc u0 u1 ×ˢ Icc v0 v1,
      |partialU (Icc u0 u1 ×ˢ Icc v0 v1) (partialV (Icc u0 u1 ×ˢ Icc v0 v1) f) p| ≤ B)
    (heU : ∀ u ∈ Icc u0 u1, |partialU (Icc u0 u1 ×ˢ Icc v0 v1) f (u,v0)| ≤ A)
    (heV : ∀ v ∈ Icc v0 v1, |partialV (Icc u0 u1 ×ˢ Icc v0 v1) f (u1,v)| ≤ A) :
    ∀ p ∈ Icc u0 u1 ×ˢ Icc v0 v1,
      |partialU (Icc u0 u1 ×ˢ Icc v0 v1) f p| ≤ A+(v1-v0)*B ∧
      |partialV (Icc u0 u1 ×ˢ Icc v0 v1) f p| ≤ A+(u1-u0)*B := by
  let D := Icc u0 u1 ×ˢ Icc v0 v1
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc hu).prod (uniqueDiffOn_Icc hv)
  have hcl : D ⊆ closure (interior D) :=
    (bn08_rectangle_calculus ordConnected_Icc ordConnected_Icc
      ⟨u0,⟨le_rfl,hu.le⟩,u1,⟨hu.le,le_rfl⟩,hu.ne⟩
      ⟨v0,⟨le_rfl,hv.le⟩,v1,⟨hv.le,le_rfl⟩,hv.ne⟩).2
  have hP := Calc.contDiffOn_partialU hD hf
  have hQ := Calc.contDiffOn_partialV hD hf
  intro p hp
  have hdU : ∀ t ∈ Icc v0 v1, HasDerivWithinAt (fun t => partialU D f (p.1,t))
      (partialU D (partialV D f) (p.1,t)) (Icc v0 v1) t := by
    intro t ht
    have hd := Calc.hasDerivWithinAt_slice_partialV (p := (p.1,t)) hp.1 (hP.differentiableOn (by norm_num) (p.1,t) ⟨hp.1,ht⟩)
    rw [Calc.partialV_partialU_comm hD hcl hf (x := (p.1,t)) ⟨hp.1,ht⟩] at hd
    exact hd
  have hdV : ∀ t ∈ Icc u0 u1, HasDerivWithinAt (fun t => partialV D f (t,p.2))
      (partialU D (partialV D f) (t,p.2)) (Icc u0 u1) t :=
    fun t ht => Calc.hasDerivWithinAt_slice_partialU (p := (t,p.2)) hp.2 (hQ.differentiableOn (by norm_num) (t,p.2) ⟨ht,hp.2⟩)
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdU
    (fun t ht => by simpa only [Real.norm_eq_abs] using hb (p.1,t) ⟨hp.1,ht⟩)
    (convex_Icc v0 v1) (show v0 ∈ Icc v0 v1 from ⟨le_rfl,hv.le⟩) hp.2
  have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdV
    (fun t ht => by simpa only [Real.norm_eq_abs] using hb (t,p.2) ⟨ht,hp.2⟩)
    (convex_Icc u0 u1) hp.1 (show u1 ∈ Icc u0 u1 from ⟨hu.le,le_rfl⟩)
  simp only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hp.2.1),
    abs_of_nonneg (sub_nonneg.mpr hp.1.2)] at h1 h2
  constructor
  · have ht := abs_sub_le (partialU D f p) (partialU D f (p.1,v0)) 0
    simp only [sub_zero] at ht
    have he := heU p.1 hp.1
    nlinarith [mul_le_mul_of_nonneg_right hp.2.2 hB]
  · have ht := abs_sub_le (partialV D f p) (partialV D f (u1,p.2)) 0
    simp only [sub_zero] at ht
    have he := heV p.2 hp.2
    rw [abs_sub_comm] at h2
    nlinarith [mul_le_mul_of_nonneg_right hp.1.1 hB]

end CriticalCollapse.B03265
