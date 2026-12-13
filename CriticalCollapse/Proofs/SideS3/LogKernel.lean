module

public import CriticalCollapse.Proofs.SideS2.C1
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The logarithmic radial kernel estimate of C3X-WL
Source: L.223–230. We use the simpler majorant
with denominator `(ρ+σ)^2-s^2`, giving `log(ρ/σ)` before weakening to `log(3ρ/σ)`.
-/

@[expose] public section
namespace CriticalCollapse.SideS3
open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.Legendre CriticalCollapse.LegendreK
  CriticalCollapse.SideS CriticalCollapse.SideS2

/-- Graph node C3X-WL (L.223–226): the P3 estimate times `z_ρ` is bounded
by an elementary rational function. -/
lemma abs_legendre_deriv_mul_zr {ρ σ s : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ)
    (hs : |s| ≤ ρ - σ) :
    |deriv legendrePExt (sideZ ρ σ s)| * sZr σ ρ s ≤
      ρ / (2 * ((ρ + σ)^2 - s^2)) := by
  have hρ : 0 < ρ := lt_of_lt_of_le hσ hσρ
  have hz := one_le_sideZ hσ (show (ρ,s) ∈ sideRegion σ from ⟨hσρ,hs⟩)
  have hd : |deriv legendrePExt (sideZ ρ σ s)| ≤ 1 / (4 * (sideZ ρ σ s + 1)) := by
    rw [← derivWithin_legendreP hz]
    exact abs_derivWithin_legendreP_le hz
  have hsq : s^2 ≤ (ρ-σ)^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  have hden : 0 < (ρ+σ)^2-s^2 := by nlinarith [mul_pos hρ hσ]
  have hz1 : 0 < sideZ ρ σ s + 1 := by linarith
  calc
    _ ≤ (1 / (4 * (sideZ ρ σ s + 1))) * sZr σ ρ s :=
      mul_le_mul_of_nonneg_right hd (sideZr_bounds hσ hσρ hs).1
    _ = (ρ^2-σ^2+s^2) / (4*ρ*((ρ+σ)^2-s^2)) := by
      have he : sideZ ρ σ s + 1 = ((ρ+σ)^2-s^2)/(2*ρ*σ) := by
        unfold sideZ
        field_simp
        ring
      rw [he]
      unfold sZr
      field_simp
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [mul_nonneg (show 0 ≤ ρ*((ρ+σ)^2-s^2) by positivity)
        (show 0 ≤ 2*ρ^2-(ρ^2-σ^2+s^2) by nlinarith)]

/-- Graph node C3X-WL (L.223–230): a pointwise logarithm-integrable majorant
for the radial kernel derivative. -/
lemma abs_gR_le_rational {ρ σ s : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ)
    (hs : |s| ≤ ρ - σ) :
    |gR σ (ρ,s)| ≤ sideKappa ρ σ *
      (1/(2*ρ) + ρ/(2*((ρ+σ)^2-s^2))) := by
  have hρ : 0 < ρ := lt_of_lt_of_le hσ hσρ
  have hk := sideK_le_kappa hσ hσρ hs
  have hκ : 0 ≤ sideKappa ρ σ := hk.1.trans hk.2
  rw [gR_eq hσ hσρ hs]
  calc
    _ ≤ |-sideK ρ σ s / (2*ρ)| +
      |sideKappa ρ σ * deriv legendrePExt (sideZ ρ σ s) * sZr σ ρ s| := abs_add_le _ _
    _ = sideK ρ σ s / (2*ρ) + sideKappa ρ σ *
      (|deriv legendrePExt (sideZ ρ σ s)| * sZr σ ρ s) := by
      rw [abs_div, abs_neg, abs_of_nonneg hk.1, abs_of_pos (by positivity : 0 < 2*ρ),
        abs_mul, abs_mul, abs_of_nonneg hκ, abs_of_nonneg (sideZr_bounds hσ hσρ hs).1]
      ring
    _ ≤ sideKappa ρ σ / (2*ρ) + sideKappa ρ σ *
      (ρ/(2*((ρ+σ)^2-s^2))) := by
      gcongr
      exact hk.2
      exact abs_legendre_deriv_mul_zr hσ hσρ hs
    _ = _ := by ring

/-- Graph node C3X-WL (L.228): the elementary symmetric rational integral. -/
lemma integral_quadratic_inv {A l : ℝ} (hl : 0 ≤ l) (hA : l < A) :
    (∫ s in -l..l, 1/(A^2-s^2)) = (1/A)*log ((A+l)/(A-l)) := by
  have hA0 : 0 < A := lt_of_le_of_lt hl hA
  have hd : ∀ s ∈ uIcc (-l) l,
      HasDerivAt (fun s => (log (A+s)-log (A-s))/(2*A)) (1/(A^2-s^2)) s := by
    intro s hs
    rw [uIcc_of_le (by linarith)] at hs
    have hp : 0 < A+s := by linarith [hs.1]
    have hm : 0 < A-s := by linarith [hs.2]
    convert ((((hasDerivAt_id s).const_add A).log hp.ne').sub
      (((hasDerivAt_const s A).sub (hasDerivAt_id s)).log hm.ne')).div_const (2*A) using 1
    · ext x
      dsimp
    · dsimp
      have hq : A^2-s^2 ≠ 0 := by nlinarith [mul_pos hp hm]
      field_simp [hq]
      ring
  have hc : ContinuousOn (fun s => 1/(A^2-s^2)) (Icc (-l) l) := by
    apply continuousOn_const.div (by fun_prop)
    intro s hs
    have hp : 0 < A+s := by linarith [hs.1]
    have hm : 0 < A-s := by linarith [hs.2]
    have : 0 < A^2-s^2 := by nlinarith [mul_pos hp hm]
    exact this.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.intervalIntegrable_of_Icc (μ := volume) (by linarith)),
    Real.log_div (by linarith : A+l ≠ 0) (by linarith : A-l ≠ 0)]
  rw [show A + -l = A-l by ring, show A - -l = A+l by ring]
  ring

/-- Graph node C3X-WL (L.228–230): the logarithmic radial total-variation bound. -/
lemma integral_abs_gR_le_log {ρ σ : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ) :
    (∫ s in -(ρ-σ)..(ρ-σ), |gR σ (ρ,s)|) ≤
      sideKappa ρ σ * (1 + (1/2)*log (3*ρ/σ)) := by
  have hρ : 0 < ρ := lt_of_lt_of_le hσ hσρ
  have hl : 0 ≤ ρ-σ := sub_nonneg.mpr hσρ
  have hab : -(ρ-σ) ≤ ρ-σ := by linarith
  have hκ : 0 ≤ sideKappa ρ σ := by unfold sideKappa; positivity
  have hc : ContinuousOn (fun s => 1/((ρ+σ)^2-s^2)) (Icc (-(ρ-σ)) (ρ-σ)) := by
    apply continuousOn_const.div (by fun_prop)
    intro s hs
    have hsq : s^2 ≤ (ρ-σ)^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 hs) 2
    have : 0 < (ρ+σ)^2-s^2 := by nlinarith [mul_pos hρ hσ]
    exact this.ne'
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) hab
  have hb := intervalIntegral.integral_mono_on hab
    ((continuousOn_gR hσ hσρ).abs.intervalIntegrable_of_Icc (μ := volume) hab)
    ((intervalIntegrable_const (c := 1/(2*ρ))).add (hi.const_mul (ρ/2)) |>.const_mul (sideKappa ρ σ))
    (fun s hs => by
      convert abs_gR_le_rational hσ hσρ (abs_le.2 hs) using 1
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring)
  have he := integral_quadratic_inv (A := ρ+σ) hl (by linarith : ρ-σ < ρ+σ)
  have heq : (ρ+σ+(ρ-σ))/(ρ+σ-(ρ-σ)) = ρ/σ := by
    field_simp [hσ.ne']
    ring
  rw [heq] at he
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul (ρ/2)),
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, he] at hb
  have hlog : 0 ≤ log (ρ/σ) := log_nonneg ((one_le_div hσ).2 hσρ)
  have hlog' : log (ρ/σ) ≤ log (3*ρ/σ) :=
    log_le_log (by positivity) (by apply div_le_div_of_nonneg_right _ hσ.le; linarith)
  have hfrac : (ρ-σ)/ρ ≤ 1 := (div_le_one hρ).2 (by linarith)
  have hfrac' : ρ/(ρ+σ) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  calc
    _ ≤ sideKappa ρ σ * ((ρ-σ)/ρ + (1/2)*(ρ/(ρ+σ))*log (ρ/σ)) := by
      convert hb using 1
      ring
    _ ≤ sideKappa ρ σ * (1 + (1/2)*log (3*ρ/σ)) := by
      apply mul_le_mul_of_nonneg_left _ hκ
      have hh := mul_le_mul_of_nonneg_right hfrac' hlog
      nlinarith

end CriticalCollapse.SideS3
