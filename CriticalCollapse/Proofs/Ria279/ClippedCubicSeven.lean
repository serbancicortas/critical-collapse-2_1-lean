module

public import CriticalCollapse.Proofs.Ria279.ClippedCalculusSeven
public import CriticalCollapse.Proofs.Ria279.ClippedCentreSeven
public import CriticalCollapse.Proofs.Ria279.ClippedErrorsContinuousSeven
public import CriticalCollapse.Proofs.Ria279.ClippedMonotonicitySeven
public import CriticalCollapse.Proofs.Ria279.Cubic

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191 Ri211

/-- R63B-3-SRC-CLIPPED, source L1098: the literal cubic source
error bulk on Delta has its source radius weight. All geometry and
centre regularity are derived; both flux assumptions use contained segments. -/
theorem r63b3srcClipped_cubic7 {D : Set (ℝ × ℝ)} {u v seam Λ c C d B : ℝ}
    (huv : u < v) (hv : v < 0) (hseam : u < seam) (hC : 0 ≤ C) (hd : 0 ≤ d) (hB : 0 ≤ B)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hdata : HasCenterData D (phiCenterLog c) Ω r φ) (hD0 : D ⊆ D0)
    (hsub : clippedDelta7 u v seam ⊆ D)
    (hp : ∀ p ∈ clippedDelta7 u v seam, |partialV D r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^d)
    (hq : ∀ p ∈ clippedDelta7 u v seam, |partialU D r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^d) (r p*|p.1|))
    (hrr : ∀ p ∈ clippedDelta7 u v seam, |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^d) ((r p)^2*|p.1|))
    (hsmall : C*|u|^2*(|u|/|v|)^d ≤ 1/64)
    (hfa : ∀ t ∈ Icc u v, (∫ s in u..min t seam,
      (partialU D (fun p => φ p-phi c p) (s,t))^2) ≤ B)
    (hfb : ∀ s ∈ Icc u (min v seam), (∫ t in s..v,
      (partialV D (fun p => φ p-phi c p) (s,t))^2) ≤ B) :
    (∫ s in u..min v seam, ∫ t in s..v, |riaErrorI D r (fun p => φ p-phi c p) (s,t)|) ≤ 16*C*(r (u,v))^2*(|u|/|v|)^d*B := by
  let f := fun p => φ p-phi c p
  let X := (|u|/|v|)^d
  let dens := fun p => (partialU D f p)^2+(partialV D f p)^2
  have hf : ContDiffOn ℝ 2 f D := hs.2.2.2.2.1.sub
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 2 (phi c) D0).mono hD0)
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hz := r63b3srcClipped_centre7 huv hseam hs hdata hD0 hsub
  have hpos : ∀ p ∈ clippedDelta7 u v seam, p.1 < p.2 → 0 < r p := by
    intro p hp' hlt
    have hh := hdata.1 p (hsub hp')
    exact lt_of_le_of_ne hh.1 (fun he => hlt.ne (hh.2.mp he.symm))
  have hgeom := r63b3srcClipped_stepZero7 huv.le hv hC hd hsmall hs hdata hsub hp hq hrr
  have hmon := r63b3srcClipped_radiusMonotone7 hseam.le hs.2.1
    (hr2.of_le (by norm_num)) hsub
    (fun p hp' => by have hh := (hgeom p hp').2.2.1; linarith)
    (fun p hp' => le_trans (by norm_num) (hgeom p hp').1)
  have hroot : (u,v) ∈ clippedDelta7 u v seam := ⟨le_rfl,le_min huv.le hseam.le,le_rfl⟩
  have hgap : v-u ≤ 4*r (u,v) := by linarith only [(hgeom _ hroot).2.2.2.2.1]
  have hr0 : 0 ≤ r (u,v) := (hdata.1 _ (hsub hroot)).1
  have hX : 0 ≤ X := Real.rpow_nonneg (by positivity) d
  have hIcont := (r63b3srcClipped_errorsContinuous7 c hs.2.1 hD0 hr2 hf hsub hz hpos).1.abs
  have hdens : ContinuousOn dens (clippedDelta7 u v seam) :=
    (((contDiffOn_partialU (n := 1) hf hs.2.1).continuousOn.pow 2).add
      ((contDiffOn_partialV (n := 1) hf hs.2.1).continuousOn.pow 2)).mono hsub
  have hcoef : 0 ≤ 2*C*r (u,v)*X := by positivity
  have hIb : ∀ p ∈ clippedDelta7 u v seam, |riaErrorI D r f p| ≤ (2*C*r (u,v)*X)*dens p := by
    intro p hp'
    have hp0 : p.1 < 0 := ((le_min_iff.mp hp'.2.1).1.trans hp'.2.2).trans_lt hv
    have hpv0 : p.2 < 0 := hp'.2.2.trans_lt hv
    have hratio : |p.1|/|p.2| ≤ |u|/|v| := by
      apply (div_le_div_of_nonneg_right (show |p.1| ≤ |u| by
        rw [abs_of_neg hp0,abs_of_neg (huv.trans hv)]; linarith only [hp'.1]) (abs_nonneg _)).trans
      apply div_le_div_of_nonneg_left (abs_nonneg _) (abs_pos.mpr hv.ne)
      rw [abs_of_neg hv,abs_of_neg hpv0]
      linarith only [hp'.2.2]
    have hpow := Real.rpow_le_rpow (by positivity) hratio hd
    by_cases he : p.1 = p.2
    · have hpEq : p = (p.1,p.1) := Prod.ext rfl he.symm
      have hrz : r p = 0 := (hdata.1 p (hsub hp')).2.mpr he
      simp only [riaErrorI,GarfR.energyErrorI,hrz,div_zero,abs_zero]
      exact mul_nonneg hcoef (add_nonneg (sq_nonneg _) (sq_nonneg _))
    · have hlt : p.1 < p.2 := lt_of_le_of_ne (le_min_iff.mp hp'.2.1).1 he
      have hQ : |partialU D r p+1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^d :=
        (hq p hp').trans (by
          have hh := mul_le_mul_of_nonneg_left (min_le_left ((r p)^2*(|p.1|/|p.2|)^d) (r p*|p.1|)) hC
          simpa only [mul_assoc] using hh)
      have hh := riaEs_errorI_pointwise (a := partialU D f p) (b := partialV D f p)
        (hpos p hp' hlt) hC (Real.rpow_nonneg (by positivity) d) (hp p hp') hQ
      have hm := mul_le_mul (hmon p hp') hpow (Real.rpow_nonneg (by positivity) d) hr0
      have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*C by positivity)
      have hm'' := mul_le_mul_of_nonneg_right hm' (show 0 ≤ dens p by dsimp [dens]; positivity)
      exact hh.trans (by dsimp only [X,dens] at hm'' ⊢; nlinarith only [hm''])
  have hi := r63b3srcClipped_bulkMono7 huv.le hseam.le hIcont (continuousOn_const.mul hdens) hIb
  simp only [Pi.mul_apply] at hi
  simp_rw [intervalIntegral.integral_const_mul] at hi
  have hdensInt := r63b3srcClipped_density7 huv.le hseam.le hB
    ((contDiffOn_partialU (n := 1) hf hs.2.1).continuousOn.mono hsub)
    ((contDiffOn_partialV (n := 1) hf hs.2.1).continuousOn.mono hsub) hfa hfb
  have hm := mul_le_mul_of_nonneg_left hdensInt hcoef
  have hlenM := mul_le_mul_of_nonneg_right hgap
    (show 0 ≤ 4*C*r (u,v)*X*B by positivity)
  dsimp only [dens,X] at hi hm hdensInt hlenM
  nlinarith only [hi,hm,hlenM]

end CriticalCollapse.Ria279
