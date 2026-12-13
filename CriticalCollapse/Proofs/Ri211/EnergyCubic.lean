module

public import CriticalCollapse.Proofs.Ri211.TriangleTools
public import CriticalCollapse.Proofs.Ri211.EnergyErrors
public import CriticalCollapse.Proofs.Ri211.EnergyStepZero

@[expose] public section
namespace CriticalCollapse.Ri211
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191

/-- Graph node RIA-ES: the complete cubic-error integral
is absorbed with coefficient 1/4, stronger than the source's 3/8. All radius
comparisons used here are derived from H-r by riaEs_stepZero. B is a common
upper bound for the actual fluxes, supplied by riaEs_supremum_control and
monotonicity of its weight in the final source application. -/
theorem riaEs_cubic_integral {D : Set (ℝ × ℝ)} {u v Λ c C d B : ℝ}
    (huv : u < v) (hv : v < 0) (hΛ : Λ ≤ 0) (hC : 0 ≤ C) (hd : 0 ≤ d) (hB : 0 ≤ B)
    (hsmall : C*|u|^2*(|u|/|v|)^d ≤ 1/64)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hdata : HasCenterData D (phiCenterLog c) Ω r φ) (hD0 : D ⊆ D0)
    (hsub : centreTriangle u v ⊆ D)
    (hp : ∀ p ∈ centreTriangle u v, |partialV D r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^d)
    (hq : ∀ p ∈ centreTriangle u v, |partialU D r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^d) (r p*|p.1|))
    (hrr : ∀ p ∈ centreTriangle u v, |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^d) ((r p)^2*|p.1|))
    (hE : ∀ q ∈ centreTriangle u v, energy D (fun p => φ p-phi c p) q ≤ B) :
    (∫ s in u..v, ∫ t in s..v, |riaErrorI D r (fun p => φ p-phi c p) (s,t)|) ≤ (1/4)*B := by
  let f := fun p => φ p-phi c p
  let X := (|u|/|v|)^d
  let dens := fun p => (partialU D f p)^2+(partialV D f p)^2
  have hf : ContDiffOn ℝ 2 f D := hs.2.2.2.2.1.sub
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 2 (phi c) D0).mono hD0)
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hz := riaIe_source_centre huv hs hdata hD0 hsub
  have hpos : ∀ p ∈ centreTriangle u v, p.1 < p.2 → 0 < r p := by
    intro p hp' hlt
    have hh := hdata.1 p (hsub hp')
    exact lt_of_le_of_ne hh.1 (fun he => hlt.ne (hh.2.mp he.symm))
  have hmon := improveA3_radius_monotonicity hs hΛ huv hsub
    (fun p hp' => (hdata.1 p (hsub hp')).1)
    (fun t ht => ⟨(hz t ht).1,(hz t ht).2.1,(hz t ht).2.2.1⟩)
  have hzero := riaEs_stepZero huv.le hv hC hd hsmall hs hdata hsub hp hq hrr
  have hroot : (u,v) ∈ centreTriangle u v := ⟨le_rfl,huv.le,le_rfl⟩
  have hr0 : 0 ≤ r (u,v) := (hdata.1 _ (hsub hroot)).1
  have hX : 0 ≤ X := Real.rpow_nonneg (by positivity) d
  have hIcont := (riaIe_errors_continuous c hs.2.1 hD0 hr2 hf hsub hz hpos).1.abs
  have hdens : ContinuousOn dens (centreTriangle u v) :=
    (((contDiffOn_partialU (n := 1) hf hs.2.1).continuousOn.pow 2).add
      ((contDiffOn_partialV (n := 1) hf hs.2.1).continuousOn.pow 2)).mono hsub
  have hcoef : 0 ≤ 2*C*r (u,v)*X := by positivity
  have hIb : ∀ p ∈ centreTriangle u v, |riaErrorI D r f p| ≤ (2*C*r (u,v)*X)*dens p := by
    intro p hp'
    have hp0 : p.1 < 0 := (hp'.2.1.trans hp'.2.2).trans_lt hv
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
    · have hlt : p.1 < p.2 := lt_of_le_of_ne hp'.2.1 he
      have hQ : |partialU D r p+1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^d :=
        (hq p hp').trans (by
          have hh := mul_le_mul_of_nonneg_left (min_le_left ((r p)^2*(|p.1|/|p.2|)^d) (r p*|p.1|)) hC
          simpa only [mul_assoc] using hh)
      have hh := riaEs_errorI_pointwise (a := partialU D f p) (b := partialV D f p)
        (hpos p hp' hlt) hC (Real.rpow_nonneg (by positivity) d) (hp p hp') hQ
      have hm := mul_le_mul (hmon.2.1 p hp') hpow (Real.rpow_nonneg (by positivity) d) hr0
      have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*C by positivity)
      have hm'' := mul_le_mul_of_nonneg_right hm' (show 0 ≤ dens p by dsimp [dens]; positivity)
      exact hh.trans (by dsimp only [X,dens] at hm'' ⊢; nlinarith only [hm''])
  have hi := riaEs_triangle_mono huv.le hIcont (continuousOn_const.mul hdens) hIb
  simp only [Pi.mul_apply] at hi
  rw [riaEs_triangle_const_mul] at hi
  have hdensInt := riaEs_density_integral huv.le hs.2.1 hf hsub hE
  have hm := mul_le_mul_of_nonneg_left hdensInt hcoef
  have hlen : v-u ≤ 4*r (u,v) := by linarith only [(hzero (u,v) hroot).2.2.2.2.1]
  have hrU : r (u,v) ≤ |u| := by
    have hh := (hzero (u,v) hroot).2.2.2.2.2
    rw [abs_of_neg (huv.trans hv)]
    linarith only [hh,hv,huv.trans hv]
  have hrSq : r (u,v)^2 ≤ |u|^2 := by nlinarith only [hr0,hrU,abs_nonneg u]
  have hlenM := mul_le_mul_of_nonneg_right hlen (show 0 ≤ 4*C*r (u,v)*X*B by positivity)
  have hrM := mul_le_mul_of_nonneg_right hrSq (show 0 ≤ 16*C*X*B by positivity)
  have hsmallM := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ 16*B by positivity)
  dsimp only [dens,X] at hi hm hdensInt hlenM hrM
  nlinarith only [hi,hm,hlenM,hrM,hsmallM]

end CriticalCollapse.Ri211
