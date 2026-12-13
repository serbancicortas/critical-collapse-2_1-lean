module

public import CriticalCollapse.Proofs.Ria279.ClippedGeometrySeven
public import CriticalCollapse.Proofs.Ria279.FifthSupremum

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull CentreExt LocRi191 Ria279

private theorem clippedVerticalTaylor {D : Set (ℝ × ℝ)} {u v seam : ℝ}
    {f : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D)
    (hsub : clippedDelta7 u v seam ⊆ D)
    (hz : ∀ t ∈ Icc u (min v seam), f (t,t) = 0 ∧ partialV D f (t,t) = 0) :
    ∃ M > 0, ∀ q ∈ clippedDelta7 u v seam, |f q| ≤ M*(q.2-q.1)^2 := by
  let Δ := clippedDelta7 u v seam
  have hcompact : IsCompact Δ := by
    rw [show Δ = centreTriangle u v ∩ {q : ℝ × ℝ | q.1 ≤ seam} from
      r63b3srcClipped_domain7 u v seam]
    exact (riaIe_triangle_compact u v).inter_right (isClosed_le continuous_fst continuous_const)
  have hfV := contDiffOn_partialV (n := 1) hf hD
  have hc := (contDiffOn_partialV (n := 0) hfV hD).continuousOn.mono hsub
  obtain ⟨N,hN⟩ := hcompact.exists_bound_of_continuousOn hc
  let M := |N|+1
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M,hM,?_⟩
  have hseg (q : ℝ × ℝ) (hq : q ∈ Δ) :
      MapsTo (fun t => (q.1,t)) (Icc q.1 q.2) Δ :=
    fun t ht => ⟨hq.1,le_min ht.1 (min_le_right _ _ |>.trans' hq.2.1),ht.2.trans hq.2.2⟩
  have hzero (q : ℝ × ℝ) (hq : q ∈ Δ) :=
    hz q.1 ⟨hq.1,le_min ((min_le_left _ _ |>.trans' hq.2.1).trans hq.2.2)
      (hq.2.1.trans (min_le_right _ _))⟩
  have hfirst (q : ℝ × ℝ) (hq : q ∈ Δ) : |partialV D f q| ≤ M*(q.2-q.1) := by
    have hle := hq.2.1.trans (min_le_left _ _)
    have hmap := hseg q hq
    have hi := Gt18p.integral_partialV hle hD hfV (fun _ ht => hsub (hmap ht))
    rw [(hzero q hq).2,sub_zero] at hi
    have hm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := q.1) (b := q.2) (C := M)
      (f := fun t => partialV D (partialV D f) (q.1,t)) (by
        intro t ht
        rw [uIoc_of_le hle] at ht
        exact (hN _ (hmap ⟨ht.1.le,ht.2⟩)).trans (by dsimp [M]; linarith [le_abs_self N]))
    rw [hi,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hle)] at hm
    exact hm
  intro q hq
  have hle := hq.2.1.trans (min_le_left _ _)
  have hmap := hseg q hq
  have hi := Gt18p.integral_partialV hle hD (hf.of_le (by norm_num)) (fun _ ht => hsub (hmap ht))
  rw [(hzero q hq).1,sub_zero] at hi
  have hm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := q.1) (b := q.2) (C := M*(q.2-q.1))
    (f := fun t => partialV D f (q.1,t)) (by
      intro t ht
      rw [uIoc_of_le hle] at ht
      rw [Real.norm_eq_abs]
      exact (hfirst _ (hmap ⟨ht.1.le,ht.2⟩)).trans
        (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) hM.le))
  rw [hi,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hle)] at hm
  simpa only [pow_two,mul_assoc] using hm

/-- K4a: C3 regularity and the two vanishing centre jets yield a finite
fifth-power coefficient for the two clipped fluxes. -/
theorem r63b4_clippedFifthEnergyFinite {D : Set (ℝ × ℝ)} {u v seam : ℝ}
    {f r : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hf : ContDiffOn ℝ 3 f D) (hsub : clippedDelta7 u v seam ⊆ D)
    (hzero : ∀ t ∈ Icc u (min v seam),
      partialU D f (t,t) = 0 ∧ partialV D f (t,t) = 0 ∧
      partialV D (partialU D f) (t,t) = 0 ∧ partialV D (partialV D f) (t,t) = 0)
    (hrad : ∀ q ∈ clippedDelta7 u v seam, (q.2-q.1)/4 ≤ r q) :
    ∃ B > 0, ∀ q ∈ clippedDelta7 u v seam, clippedEnergy7 D f q.1 q.2 seam ≤ B*(r q)^5 := by
  have hA : ContDiffOn ℝ 2 (partialU D f) D := contDiffOn_partialU (n := 2) hf hD
  have hB : ContDiffOn ℝ 2 (partialV D f) D := contDiffOn_partialV (n := 2) hf hD
  obtain ⟨MA,hMA,hAb⟩ := clippedVerticalTaylor hD hA hsub
    (fun t ht => ⟨(hzero t ht).1,(hzero t ht).2.2.1⟩)
  obtain ⟨MB,hMB,hBb⟩ := clippedVerticalTaylor hD hB hsub
    (fun t ht => ⟨(hzero t ht).2.1,(hzero t ht).2.2.2⟩)
  let M := MA+MB
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨2*M^2*(4:ℝ)^5+1,by positivity,?_⟩
  intro q hq
  have huv := hq.2.1.trans (min_le_left _ _)
  let gap := q.2-q.1
  have hgap : 0 ≤ gap := sub_nonneg.mpr huv
  have hr : 0 ≤ r q := by linarith only [hrad q hq,hgap]
  have hQ : clippedDelta7 q.1 q.2 seam ⊆ clippedDelta7 u v seam := fun p hp =>
    ⟨hq.1.trans hp.1,hp.2.1,hp.2.2.trans hq.2.2⟩
  have hbound : ∀ p ∈ clippedDelta7 q.1 q.2 seam,
      (partialU D f p)^2 ≤ M^2*gap^4 ∧ (partialV D f p)^2 ≤ M^2*gap^4 := by
    intro p hp
    have hpg : 0 ≤ p.2-p.1 := sub_nonneg.mpr (hp.2.1.trans (min_le_left _ _))
    have hpg' : p.2-p.1 ≤ gap := by dsimp [gap]; linarith only [hp.1,hp.2.2]
    have hsq : (p.2-p.1)^2 ≤ gap^2 := pow_le_pow_left₀ hpg hpg' 2
    have ha : |partialU D f p| ≤ M*gap^2 := by
      exact (hAb p (hQ hp)).trans (mul_le_mul
        (by dsimp [M]; linarith only [hMA,hMB]) hsq (sq_nonneg _) (by positivity))
    have hb : |partialV D f p| ≤ M*gap^2 := by
      exact (hBb p (hQ hp)).trans (mul_le_mul
        (by dsimp [M]; linarith only [hMA,hMB]) hsq (sq_nonneg _) (by positivity))
    have ha2 := pow_le_pow_left₀ (abs_nonneg (partialU D f p)) ha 2
    have hb2 := pow_le_pow_left₀ (abs_nonneg (partialV D f p)) hb 2
    rw [sq_abs] at ha2 hb2
    constructor <;> nlinarith only [ha2,hb2]
  have hcA : ContinuousOn (fun s : ℝ => (partialU D f (s,q.2))^2) (Icc q.1 (min q.2 seam)) :=
    (hA.continuousOn.pow 2).comp (by fun_prop)
      (fun s hs => hsub (hQ ⟨hs.1,hs.2,le_rfl⟩))
  have hcB : ContinuousOn (fun t : ℝ => (partialV D f (q.1,t))^2) (Icc q.1 q.2) :=
    (hB.continuousOn.pow 2).comp (by fun_prop)
      (fun t ht => hsub (hQ ⟨le_rfl,le_min ht.1 (hq.2.1.trans (min_le_right _ _)),ht.2⟩))
  have hia := hcA.intervalIntegrable_of_Icc (μ := volume) hq.2.1
  have hib := hcB.intervalIntegrable_of_Icc (μ := volume) huv
  have hiA := intervalIntegral.integral_mono_on hq.2.1 hia intervalIntegrable_const
    (fun s hs => (hbound (s,q.2) ⟨hs.1,hs.2,le_rfl⟩).1)
  have hiB := intervalIntegral.integral_mono_on huv hib intervalIntegrable_const
    (fun t ht => (hbound (q.1,t) ⟨le_rfl,le_min ht.1 (hq.2.1.trans (min_le_right _ _)),ht.2⟩).2)
  rw [intervalIntegral.integral_const] at hiA hiB
  simp only [smul_eq_mul] at hiA hiB
  have hE : clippedEnergy7 D f q.1 q.2 seam ≤ 2*M^2*gap^5 := by
    dsimp only [clippedEnergy7]
    dsimp only [gap] at hiA hiB ⊢
    have hw := mul_le_mul_of_nonneg_right
      (sub_le_sub_right (min_le_left q.2 seam) q.1)
      (show 0 ≤ M^2*(q.2-q.1)^4 by positivity)
    nlinarith only [hiA,hiB,hw]
  have hgapR : gap ≤ 4*r q := by linarith only [hrad q hq]
  have hp5 := pow_le_pow_left₀ hgap hgapR 5
  have hm := mul_le_mul_of_nonneg_left hp5 (show 0 ≤ 2*M^2 by positivity)
  rw [mul_pow] at hm
  have hpos5 : 0 ≤ (r q)^5 := pow_nonneg hr 5
  nlinarith only [hE,hm,hpos5]

end CriticalCollapse.RrChainA
