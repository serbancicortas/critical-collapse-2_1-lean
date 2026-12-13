module

public import CriticalCollapse.Proofs.Ria279.ClippedRadiusSeven
public import CriticalCollapse.Proofs.Ri211.EnergyStepZero

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191

/-- R63B-3-SRC-CLIPPED, RR-63B-STEPS L143,L157: all preliminary
quarter-radius comparisons follow from the source pointwise error weights
and smallness on Delta, without estimates on the discarded triangle. -/
theorem r63b3srcClipped_stepZero7 {D : Set (ℝ × ℝ)} {u v seam Λ c C d : ℝ}
    (huv : u ≤ v) (hv : v < 0) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hsmall : C*|u|^2*(|u|/|v|)^d ≤ 1/64)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hdata : HasCenterData D (phiCenterLog c) Ω r φ)
    (hsub : clippedDelta7 u v seam ⊆ D)
    (hp : ∀ p ∈ clippedDelta7 u v seam, |partialV D r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^d)
    (hq : ∀ p ∈ clippedDelta7 u v seam, |partialU D r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^d) (r p*|p.1|))
    (hrr : ∀ p ∈ clippedDelta7 u v seam, |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^d) ((r p)^2*|p.1|)) :
    ∀ p ∈ clippedDelta7 u v seam,
      1/4 ≤ partialV D r p ∧ partialV D r p ≤ 3/4 ∧
      1/4 ≤ -partialU D r p ∧ -partialU D r p ≤ 3/4 ∧
      (p.2-p.1)/4 ≤ r p ∧ r p ≤ 3*(p.2-p.1)/4 := by
  have hu := huv.trans_lt hv
  have hVU : |v| ≤ |u| := by rw [abs_of_neg hu,abs_of_neg hv]; linarith only [huv]
  have hXone : 1 ≤ (|u|/|v|)^d := Real.one_le_rpow
    ((one_le_div (abs_pos.mpr hv.ne)).2 hVU) hd
  have hsmall' : C*|u|^2 ≤ 1/64 := by
    have hh := mul_le_mul_of_nonneg_left hXone (show 0 ≤ C*|u|^2 by positivity)
    linarith only [hh,hsmall]
  have hupper := r63b3srcClipped_radiusUpper7 huv hv hC hsmall' hs hdata hsub
    (fun p hp' => by
      have hh := (hrr p hp').trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC)
      simpa only [mul_assoc] using hh)
  have hgeom (p : ℝ × ℝ) (hp' : p ∈ clippedDelta7 u v seam) :
      r p^2*(|p.1|/|p.2|)^d ≤ |u|^2*(|u|/|v|)^d := by
    have hp0 : p.1 < 0 := ((le_min_iff.mp hp'.2.1).1.trans hp'.2.2).trans_lt hv
    have hpv0 : p.2 < 0 := hp'.2.2.trans_lt hv
    have hU : |p.1| ≤ |u| := by rw [abs_of_neg hp0,abs_of_neg hu]; linarith only [hp'.1]
    have hV : |v| ≤ |p.2| := by rw [abs_of_neg hpv0,abs_of_neg hv]; linarith only [hp'.2.2]
    have hratio : |p.1|/|p.2| ≤ |u|/|v| :=
      (div_le_div_of_nonneg_right hU (abs_nonneg _)).trans
        (div_le_div_of_nonneg_left (abs_nonneg _) (abs_pos.mpr hv.ne) hV)
    have hrp := (hdata.1 _ (hsub hp')).1
    have hrU : r p ≤ |u| := (hupper p hp').trans (by
      rw [abs_of_neg hu]
      linarith only [hp'.1,hpv0])
    have hr2 : r p^2 ≤ |u|^2 := by nlinarith only [hrp,hrU,abs_nonneg u]
    exact mul_le_mul hr2 (Real.rpow_le_rpow (by positivity) hratio hd)
      (Real.rpow_nonneg (by positivity) d) (sq_nonneg _)
  have hder : ∀ p ∈ clippedDelta7 u v seam,
      1/4 ≤ partialV D r p ∧ partialV D r p ≤ 3/4 ∧
      1/4 ≤ -partialU D r p ∧ -partialU D r p ≤ 3/4 := by
    intro p hp'
    have hh := mul_le_mul_of_nonneg_left (hgeom p hp') hC
    have hP : |partialV D r p-1/2| ≤ 1/64 := (hp p hp').trans (by nlinarith only [hh,hsmall])
    have hQ : |partialU D r p+1/2| ≤ 1/64 := (hq p hp').trans
      ((mul_le_mul_of_nonneg_left (min_le_left _ _) hC).trans (by nlinarith only [hh,hsmall]))
    obtain ⟨hPl,hPu⟩ := abs_le.mp hP
    obtain ⟨hQl,hQu⟩ := abs_le.mp hQ
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  intro p hp'
  obtain ⟨hvl,hvu,hul,huu⟩ := hder p hp'
  refine ⟨hvl,hvu,hul,huu,?_⟩
  have hseg : ∀ t ∈ Icc p.1 p.2, (p.1,t) ∈ clippedDelta7 u v seam :=
    fun t ht => ⟨hp'.1,le_min ht.1 (le_min_iff.mp hp'.2.1).2,ht.2.trans hp'.2.2⟩
  have hr1 : ContDiffOn ℝ 1 r D := hs.2.2.2.1.of_le (by norm_num)
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hi := Energy2.integral_partialV_segment (a := p.1) (b := p.2) (u := p.1) hs.2.1 hr1
    (by simpa only [uIcc_of_le (le_min_iff.mp hp'.2.1).1] using (fun t ht => hsub (hseg t ht)))
  have hz := (hdata.1 _ (hsub (hseg p.1 ⟨le_rfl,(le_min_iff.mp hp'.2.1).1⟩))).2.mpr rfl
  rw [hz,sub_zero] at hi
  have hic : IntervalIntegrable (fun t => partialV D r (p.1,t)) volume p.1 p.2 :=
    ((contDiffOn_partialV (n := 1) hr2 hs.2.1).continuousOn.comp (by fun_prop)
      (fun t ht => hsub (hseg t ht))).intervalIntegrable_of_Icc (le_min_iff.mp hp'.2.1).1
  have hlow := intervalIntegral.integral_mono_on (le_min_iff.mp hp'.2.1).1 intervalIntegrable_const hic
    (fun t ht => (hder _ (hseg t ht)).1)
  have hhigh := intervalIntegral.integral_mono_on (le_min_iff.mp hp'.2.1).1 hic intervalIntegrable_const
    (fun t ht => (hder _ (hseg t ht)).2.1)
  rw [intervalIntegral.integral_const,hi] at hlow hhigh
  simp only [smul_eq_mul] at hlow hhigh
  constructor <;> linarith only [hlow,hhigh]

end CriticalCollapse.Ria279
