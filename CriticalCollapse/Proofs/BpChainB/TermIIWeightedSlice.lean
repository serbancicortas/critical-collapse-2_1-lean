module

public import CriticalCollapse.Proofs.BpChainB.ThetaEnergy
public import CriticalCollapse.Proofs.BpChainB.TermIAnalysis

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory

/-- BP-PERT-b#terms,: weighted
Cauchy-Schwarz on a closed incoming segment, with no nonvanishing condition
on either scalar factor. -/
theorem interval_weighted_cross_energy {a b : ℝ} {w f g : ℝ → ℝ}
    (hab : a ≤ b) (hw : ContinuousOn w (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hpos : ∀ t ∈ Icc a b, 0 < w t) :
    (∫ t in a..b, |f t| *|g t|)^2 ≤
      (∫ t in a..b, w t*(f t)^2)*(∫ t in a..b, (w t)⁻¹*(g t)^2) := by
  have hs : ∀ t ∈ Icc a b, 0 < Real.sqrt (w t) := fun t ht => Real.sqrt_pos.2 (hpos t ht)
  have hcs := interval_cross_energy hab (hw.sqrt.mul hf)
    ((hw.sqrt.inv₀ (fun t ht => (hs t ht).ne')).mul hg)
  have hprod : (∫ t in a..b, |Real.sqrt (w t)*f t| *|(Real.sqrt (w t))⁻¹*g t|) =
      ∫ t in a..b, |f t| *|g t| := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc a b := by simpa only [uIcc_of_le hab] using ht
    dsimp only
    rw [abs_mul,abs_mul,abs_inv,abs_of_nonneg (Real.sqrt_nonneg _)]
    field_simp [(hs t ht').ne']
  have hf2 : (∫ t in a..b, (Real.sqrt (w t)*f t)^2) = ∫ t in a..b, w t*(f t)^2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc a b := by simpa only [uIcc_of_le hab] using ht
    dsimp only
    rw [mul_pow,Real.sq_sqrt (hpos t ht').le]
  have hg2 : (∫ t in a..b, ((Real.sqrt (w t))⁻¹*g t)^2) = ∫ t in a..b, (w t)⁻¹*(g t)^2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc a b := by simpa only [uIcc_of_le hab] using ht
    dsimp only
    rw [mul_pow,inv_pow,Real.sq_sqrt (hpos t ht').le]
  dsimp only [Pi.mul_apply,Pi.inv_apply] at hcs
  rw [hprod,hf2,hg2] at hcs
  exact hcs

/-- BP-PERT-b#terms,: the exact
weighted Cauchy-Schwarz split of the actual Term II slice, retaining the
source gamma-weighted scalar energy and the factor four. -/
theorem termII_weighted_slice {u0 u E : ℝ} {gamma b dR phiU : ℝ → ℝ}
    (hu : u ∈ Ico u0 0)
    (hg : ContinuousOn gamma (Icc u0 u)) (hb : ContinuousOn b (Icc u0 u))
    (hd : ContinuousOn dR (Icc u0 u)) (hp : ContinuousOn phiU (Icc u0 u))
    (hgpos : ∀ t ∈ Icc u0 u, 0 < gamma t)
    (henergy : (∫ t in u0..u, |t| *(gamma t)⁻¹*(phiU t)^2) ≤ E) :
    (∫ t in u0..u, 2*|t|^(-3/2 : ℝ)*|dR t| *|phiU t| *Real.exp (-b t))^2 ≤
      E*(∫ t in u0..u, 4*|t|^(-4 : ℝ)*gamma t*Real.exp (-2*b t)*(dR t)^2) := by
  have hr : ∀ t ∈ Icc u0 u, 0 < |t| := fun t ht => abs_pos.mpr (ht.2.trans_lt hu.2).ne
  have hrc : ContinuousOn (fun t : ℝ => |t|) (Icc u0 u) := continuousOn_id.abs
  have hpow : ContinuousOn (fun t => |t|^(-3/2 : ℝ)) (Icc u0 u) :=
    hrc.rpow_const (fun t ht => Or.inl (hr t ht).ne')
  have hgc : ContinuousOn (fun t => 2*|t|^(-3/2 : ℝ)*|dR t| *Real.exp (-b t)) (Icc u0 u) :=
    ((hpow.const_mul 2).mul hd.abs).mul hb.neg.rexp
  have hCS := interval_weighted_cross_energy hu.1
    (hrc.mul (hg.inv₀ (fun t ht => (hgpos t ht).ne'))) hp hgc
    (fun t ht => mul_pos (hr t ht) (inv_pos.2 (hgpos t ht)))
  have hprod : (∫ t in u0..u, |phiU t| *|2*|t|^(-3/2 : ℝ)*|dR t| *Real.exp (-b t)|) =
      ∫ t in u0..u, 2*|t|^(-3/2 : ℝ)*|dR t| *|phiU t| *Real.exp (-b t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*|t|^(-3/2 : ℝ)*|dR t| *Real.exp (-b t))]
    ring
  have heq : (∫ t in u0..u, (|t| *(gamma t)⁻¹)⁻¹*
      (2*|t|^(-3/2 : ℝ)*|dR t| *Real.exp (-b t))^2) =
      ∫ t in u0..u, 4*|t|^(-4 : ℝ)*gamma t*Real.exp (-2*b t)*(dR t)^2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc u0 u := by simpa only [uIcc_of_le hu.1] using ht
    have he : Real.exp (-b t)^2 = Real.exp (-2*b t) := by
      rw [pow_two, ← Real.exp_add]; congr 1; ring
    have hp2 : (|t|^(-3/2 : ℝ))^2 = |t|^(-3 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hr t ht').le]
      norm_num
    have hpow4 : |t|⁻¹*|t|^(-3 : ℝ) = |t|^(-4 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add (hr t ht')]
      norm_num
    dsimp only
    simp only [mul_inv_rev,inv_inv,mul_pow,sq_abs,hp2,he]
    calc
      _ = 4*(|t|⁻¹*|t|^(-3 : ℝ))*gamma t*Real.exp (-2*b t)*(dR t)^2 := by ring
      _ = _ := by rw [hpow4]
  dsimp only [Pi.mul_apply,Pi.inv_apply] at hCS
  rw [hprod,heq] at hCS
  exact hCS.trans (mul_le_mul_of_nonneg_right henergy
    (intervalIntegral.integral_nonneg hu.1 (fun t ht => by have := (hgpos t ht).le; positivity)))

end CriticalCollapse.BpChainB
