module

public import CriticalCollapse.Proofs.Ria279.ClippedGeometrySeven
public import CriticalCollapse.Proofs.Riabc272.Averages

@[expose] public section
namespace CriticalCollapse.Prio8
open Set Filter Topology MeasureTheory Ria279 Riabc272

/-- Graph node R63B-3, continuous clipped energy (RR-63B-STEPS L129,
L153–157; F-RIA-2): the affine incoming average before normalization is
continuous on a set closed under its clipped past. -/
theorem r63b3_clippedIncomingAverage_continuous {S : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} {seam : ℝ}
    (hf : ContinuousOn f S)
    (horder : ∀ p ∈ S, p.1 ≤ min p.2 seam)
    (hpast : ∀ p ∈ S, clippedDelta7 p.1 p.2 seam ⊆ S) :
    ContinuousOn (fun p => ∫ σ in (0:ℝ)..1,
      f (p.1+σ*(min p.2 seam-p.1),p.2)) S := by
  let clamp := fun t : ℝ => max 0 (min 1 t)
  have hclb (t : ℝ) : 0 ≤ clamp t ∧ clamp t ≤ 1 :=
    ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  let F := fun (p : S) (t : ℝ) => f (p.1.1+clamp t*(min p.1.2 seam-p.1.1),p.1.2)
  have hF : Continuous F.uncurry := by
    apply hf.comp_continuous (by dsimp [clamp]; fun_prop)
    intro z
    have ho := horder z.1 z.1.property
    have hb := hclb z.2
    apply hpast z.1 z.1.property
    change z.1.1.1 ≤ z.1.1.1+clamp z.2*(min z.1.1.2 seam-z.1.1.1) ∧
      z.1.1.1+clamp z.2*(min z.1.1.2 seam-z.1.1.1) ≤ min z.1.1.2 seam ∧
      z.1.1.2 ≤ z.1.1.2
    exact ⟨by nlinarith [mul_nonneg hb.1 (sub_nonneg.mpr ho)],
      by nlinarith [mul_nonneg (by linarith : 0 ≤ 1-clamp z.2) (sub_nonneg.mpr ho)],le_rfl⟩
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hF (0:ℝ) 1
  apply continuousOn_iff_continuous_domRestrict.2
  convert hi using 1
  funext p
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : 0 ≤ t ∧ t ≤ 1 := by simpa using ht
  simp only [F,clamp,min_eq_right ht'.2,max_eq_right ht'.1]

/-- Graph node R63B-3, clipped normalization (RR-63B-STEPS L129,
L153–157; F-RIA-2): the incoming flux divided by v-u has a continuous
zero centre value when its integrand vanishes at the centre. This includes
the seam vertex, without assuming continuity of the clipping fraction. -/
theorem r63b3_clippedNormalizedIncoming_continuous {S : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} {seam : ℝ}
    (hf : ContinuousOn f S)
    (horder : ∀ p ∈ S, p.1 ≤ min p.2 seam)
    (hpast : ∀ p ∈ S, clippedDelta7 p.1 p.2 seam ⊆ S)
    (hzero : ∀ t, (t,t) ∈ S → f (t,t) = 0) :
    ContinuousOn (fun p => (min p.2 seam-p.1)/(p.2-p.1) *
      ∫ σ in (0:ℝ)..1, f (p.1+σ*(min p.2 seam-p.1),p.2)) S := by
  let A := fun p : ℝ × ℝ => ∫ σ in (0:ℝ)..1,
    f (p.1+σ*(min p.2 seam-p.1),p.2)
  have hA : ContinuousOn A S := r63b3_clippedIncomingAverage_continuous hf horder hpast
  have hfrac : ∀ p ∈ S, |(min p.2 seam-p.1)/(p.2-p.1)| ≤ 1 := by
    intro p hp
    have ho := horder p hp
    have huv := ho.trans (min_le_left _ _)
    by_cases he : p.1 = p.2
    · simp [he]
    · have hd : 0 < p.2-p.1 := sub_pos.mpr (lt_of_le_of_ne huv he)
      rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr ho) hd.le),div_le_one hd]
      linarith only [min_le_left p.2 seam]
  intro p hp
  by_cases he : p.1 = p.2
  · have hm : min p.2 seam = p.1 := le_antisymm
      ((min_le_left _ _).trans he.symm.le) (horder p hp)
    have ha0 : A p = 0 := by
      simp only [A,hm,sub_self,mul_zero,add_zero]
      rw [show p = (p.1,p.1) from Prod.ext rfl he.symm] at hp ⊢
      simp [hzero _ hp]
    have hlim : Tendsto (fun q => |A q|) (𝓝[S] p) (𝓝 0) := by
      have hh := (hA p hp).abs
      change Tendsto (fun q => |A q|) (𝓝[S] p) (𝓝 |A p|) at hh
      simpa only [ha0,abs_zero] using hh
    have hb : ∀ᶠ q in 𝓝[S] p,
        |(min q.2 seam-q.1)/(q.2-q.1)*A q| ≤ |A q| := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hfrac q hq)
    have hz := squeeze_zero' (Eventually.of_forall (fun q => abs_nonneg
      ((min q.2 seam-q.1)/(q.2-q.1)*A q))) hb hlim
    have hz' : Tendsto (fun q => (min q.2 seam-q.1)/(q.2-q.1)*A q) (𝓝[S] p) (𝓝 0) :=
      (tendsto_zero_iff_norm_tendsto_zero).2 (by simpa only [Real.norm_eq_abs] using hz)
    change Tendsto (fun q => (min q.2 seam-q.1)/(q.2-q.1)*A q) (𝓝[S] p)
      (𝓝 ((min p.2 seam-p.1)/(p.2-p.1)*A p))
    simpa only [ha0,mul_zero] using hz'
  · exact ((((continuousOn_snd.inf continuousOn_const).sub continuousOn_fst) p hp).div
      ((continuousOn_snd.sub continuousOn_fst) p hp)
      (sub_ne_zero.mpr (Ne.symm he))).mul (hA p hp)

/-- Graph node R63B-3, source normalization (RR-63B-STEPS L153–157):
the clipped affine average is exactly its incoming flux divided by v-u.
The identity also holds at the centre and at the seam. -/
theorem r63b3_clippedNormalizedIncoming_eq (f : ℝ × ℝ → ℝ) (seam : ℝ)
    (p : ℝ × ℝ) :
    (min p.2 seam-p.1)/(p.2-p.1) *
      (∫ σ in (0:ℝ)..1, f (p.1+σ*(min p.2 seam-p.1),p.2)) =
      (∫ s in p.1..min p.2 seam, f (s,p.2))/(p.2-p.1) := by
  have hi := intervalIntegral.smul_integral_comp_add_mul (fun t => f (t,p.2))
    (a := (0:ℝ)) (b := 1) (min p.2 seam-p.1) p.1
  simp only [smul_eq_mul,mul_zero,add_zero,mul_one,add_sub_cancel] at hi
  rw [show (min p.2 seam-p.1)/(p.2-p.1) *
      (∫ σ in (0:ℝ)..1, f (p.1+σ*(min p.2 seam-p.1),p.2)) =
      ((min p.2 seam-p.1) *
        (∫ σ in (0:ℝ)..1, f (p.1+(min p.2 seam-p.1)*σ,p.2)))/(p.2-p.1) by
        simp only [mul_comm]; ring,hi]

/-- Graph node R63B-3, outgoing average (RR-63B-STEPS L153–157):
the outgoing affine average is continuous on clipped-past-closed sets;
no uncut triangle outside the solution domain is used. -/
theorem r63b3_clippedOutgoingAverage_continuous {S : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} {seam : ℝ}
    (hf : ContinuousOn f S)
    (horder : ∀ p ∈ S, p.1 ≤ min p.2 seam)
    (hpast : ∀ p ∈ S, clippedDelta7 p.1 p.2 seam ⊆ S) :
    ContinuousOn (averageV f) S := by
  let clamp := fun t : ℝ => max 0 (min 1 t)
  have hclb (t : ℝ) : 0 ≤ clamp t ∧ clamp t ≤ 1 :=
    ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  let F := fun (p : S) (t : ℝ) => f (p.1.1,p.1.1+clamp t*(p.1.2-p.1.1))
  have hF : Continuous F.uncurry := by
    apply hf.comp_continuous (by dsimp [clamp]; fun_prop)
    intro z
    have ho := horder z.1 z.1.property
    have huv := ho.trans (min_le_left _ _)
    have hb := hclb z.2
    apply hpast z.1 z.1.property
    change z.1.1.1 ≤ z.1.1.1 ∧
      z.1.1.1 ≤ min (z.1.1.1+clamp z.2*(z.1.1.2-z.1.1.1)) seam ∧
      z.1.1.1+clamp z.2*(z.1.1.2-z.1.1.1) ≤ z.1.1.2
    exact ⟨le_rfl,le_min (by nlinarith [mul_nonneg hb.1 (sub_nonneg.mpr huv)])
      (ho.trans (min_le_right _ _)),
      by nlinarith [mul_nonneg (by linarith : 0 ≤ 1-clamp z.2) (sub_nonneg.mpr huv)]⟩
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hF (0:ℝ) 1
  apply continuousOn_iff_continuous_domRestrict.2
  convert hi using 1
  funext p
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : 0 ≤ t ∧ t ≤ 1 := by simpa using ht
  simp only [F,clamp,min_eq_right ht'.2,max_eq_right ht'.1]

end CriticalCollapse.Prio8
