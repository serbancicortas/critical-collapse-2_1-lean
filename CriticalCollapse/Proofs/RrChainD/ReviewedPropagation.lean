module

public import CriticalCollapse.Proofs.RrChainD.Propagation

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set

/-- Graph node RR-65-6 (BDFAM-CLOSE section 2.5): each solution is
integrated only in its own outgoing interval. This estimate includes both
endpoints and uses no comparison at intermediate spacetime points. -/
theorem rr656_intervalVariation {f d : ℝ → ℝ} {a x B : ℝ}
    (hx : x ∈ Icc a 0)
    (hd : ∀ t ∈ Icc a 0, HasDerivWithinAt f (d t) (Icc a 0) t)
    (hB : ∀ t ∈ Icc a 0, |d t| ≤ B) :
    |f x - f a| ≤ B * |a| := by
  have ha : a ∈ Icc a 0 := ⟨le_rfl, hx.1.trans hx.2⟩
  have HB : 0 ≤ B := (abs_nonneg (d a)).trans (hB a ha)
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun t ht => by simpa only [Real.norm_eq_abs] using hB t ht)
    (convex_Icc a 0) ha hx
  have hdist : |x-a| ≤ |a| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1), abs_of_nonpos ha.2]
    linarith [hx.2]
  have H' : |f x - f a| ≤ B * |x - a| := by
    simpa only [Real.norm_eq_abs] using H
  exact H'.trans (mul_le_mul_of_nonneg_left hdist HB)

/-- Graph node RR-65-6 (BDFAM-CLOSE section 2.5;
C-AQ): propagation with the printed first-strip -10 endpoint remainder,
the proven -12 slopes, the scalar scaling factor, and both actual chart
widths. The output uses exactly the reviewed square-root tilde-width form.
This is an analytic helper, not an assumption of the missing source inputs. -/
theorem rr656_reviewedPropagation
    {fE fB dE dB : ℝ → ℝ} {wE vE w v U eps k eta C4 C6 κ Q coeff : ℝ}
    (hw : w ∈ Icc wE 0) (hv : v ∈ Icc vE 0)
    (hU : 0 < U) (hU1 : U ≤ 1) (heps : 0 ≤ eps) (heps1 : eps ≤ 1)
    (hC4 : 0 ≤ C4) (hC6 : 0 ≤ C6) (hκ : 0 ≤ κ) (hQ : 0 ≤ Q)
    (hcoeff : |coeff| ≤ 1)
    (hE : ∀ x ∈ Icc wE 0, HasDerivWithinAt fE (dE x) (Icc wE 0) x)
    (hB : ∀ x ∈ Icc vE 0, HasDerivWithinAt fB (dB x) (Icc vE 0) x)
    (hDE : ∀ x ∈ Icc wE 0, |dE x| ≤ C6 * U ^ (-12 : ℝ))
    (hDB : ∀ x ∈ Icc vE 0, |dB x| ≤ C6 * U ^ (-12 : ℝ))
    (hmatch : |fE wE - coeff * fB vE| ≤
      C4 * eps * (U ^ (-k - eta) + |vE| * U ^ (-10 : ℝ)))
    (hwidth : |wE| ≤ κ * |vE|)
    (hthin : Real.sqrt |vE| ≤ eps)
    (hcompare : Real.sqrt |vE| ≤ Q * |wE| ^ ((1 : ℝ) / 2)) :
    |fE w - coeff * fB v| ≤
      (C4 + (C4 + C6 * (κ + 1)) * Q) * eps *
        (U ^ (-k - eta) + |wE| ^ ((1 : ℝ) / 2) * U ^ (-20 : ℝ)) := by
  have h10 : U ^ (-10 : ℝ) ≤ U ^ (-20 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hU hU1 (by norm_num)
  have h12 : U ^ (-12 : ℝ) ≤ U ^ (-20 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hU hU1 (by norm_num)
  have hvarE := rr656_intervalVariation hw hE hDE
  have hvarB := rr656_intervalVariation hv hB hDB
  have h10' := mul_le_mul_of_nonneg_left h10 (abs_nonneg vE)
  have hmatch' : |fE wE - coeff * fB vE| ≤
      C4 * eps * (U ^ (-k - eta) + |vE| * U ^ (-20 : ℝ)) := by
    exact hmatch.trans (mul_le_mul_of_nonneg_left (add_le_add_right h10' _)
      (mul_nonneg hC4 heps))
  have htri : |fE w - coeff * fB v| ≤
      |fE w - fE wE| + |fE wE - coeff * fB vE| + |fB v - fB vE| := by
    have H := abs_sub_le (fE w) (fE wE) (coeff * fB v)
    have H' := abs_sub_le (fE wE) (coeff * fB vE) (coeff * fB v)
    have H'' : |coeff * fB vE - coeff * fB v| ≤ |fB v - fB vE| := by
      rw [← mul_sub, abs_mul, abs_sub_comm]
      exact mul_le_of_le_one_left (abs_nonneg _) hcoeff
    linarith
  have hvar : |fE w - fE wE| + |fB v - fB vE| ≤
      C6 * (κ + 1) * |vE| * U ^ (-20 : ℝ) := by
    have HE : C6 * U ^ (-12 : ℝ) * |wE| ≤
        C6 * U ^ (-20 : ℝ) * (κ * |vE|) := by gcongr
    have HB : C6 * U ^ (-12 : ℝ) * |vE| ≤
        C6 * U ^ (-20 : ℝ) * |vE| := by gcongr
    nlinarith only [hvarE, hvarB, HE, HB]
  have hs : |vE| ≤ Real.sqrt |vE| := by
    have hs1 : Real.sqrt |vE| ≤ 1 := hthin.trans heps1
    have hs0 := Real.sqrt_nonneg |vE|
    nlinarith [Real.sq_sqrt (abs_nonneg vE)]
  have hsmall : |vE| ≤ eps * Real.sqrt |vE| := by
    nlinarith [Real.sq_sqrt (abs_nonneg vE),
      mul_le_mul_of_nonneg_right hthin (Real.sqrt_nonneg |vE|)]
  have hfirst : C4 * eps * U ^ (-k - eta) ≤
      (C4 + (C4 + C6 * (κ + 1)) * Q) * eps * U ^ (-k - eta) := by
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have hlast : (C4 * eps * |vE| + C6 * (κ + 1) * |vE|) * U ^ (-20 : ℝ) ≤
      ((C4 + C6 * (κ + 1)) * Q) * eps *
        |wE| ^ ((1 : ℝ) / 2) * U ^ (-20 : ℝ) := by
    have H1 : C4 * eps * |vE| ≤ C4 * eps * Real.sqrt |vE| := by gcongr
    have H2 : C6 * (κ + 1) * |vE| ≤ C6 * (κ + 1) * (eps * Real.sqrt |vE|) := by gcongr
    have H3 : (C4 + C6 * (κ + 1)) * eps * Real.sqrt |vE| ≤
        (C4 + C6 * (κ + 1)) * eps * (Q * |wE| ^ ((1 : ℝ) / 2)) := by gcongr
    have HH : C4 * eps * |vE| + C6 * (κ + 1) * |vE| ≤
        (C4 + C6 * (κ + 1)) * Q * eps * |wE| ^ ((1 : ℝ) / 2) := by nlinarith only [H1, H2, H3]
    exact mul_le_mul_of_nonneg_right HH (Real.rpow_nonneg hU.le _)
  have hlast' : ((C4 + C6 * (κ + 1)) * Q) * eps *
      |wE| ^ ((1 : ℝ) / 2) * U ^ (-20 : ℝ) ≤
      (C4 + (C4 + C6 * (κ + 1)) * Q) * eps *
      |wE| ^ ((1 : ℝ) / 2) * U ^ (-20 : ℝ) := by
    gcongr
    linarith
  nlinarith only [htri, hmatch', hvar, hfirst, hlast, hlast']

/-- Graph node RR-65-6 (BDFAM-CLOSE section 2.5): the lower first
Jacobian bound supplies the exact square-root width conversion used in
`rr656_reviewedPropagation`. No higher chart derivative is needed. -/
theorem rr656_widthSquareRoot {vE wE κlo : ℝ} (hκlo : 0 < κlo)
    (hw : κlo * |vE| ≤ |wE|) :
    Real.sqrt |vE| ≤ κlo ^ (-(1 : ℝ) / 2) * |wE| ^ ((1 : ℝ) / 2) := by
  have H := Real.rpow_le_rpow (abs_nonneg vE)
    ((le_div_iff₀ hκlo).mpr (by simpa only [mul_comm] using hw))
    (show (0 : ℝ) ≤ 1/2 by norm_num)
  rw [Real.div_rpow (abs_nonneg wE) hκlo.le] at H
  simpa only [Real.sqrt_eq_rpow, show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring,
    Real.rpow_neg hκlo.le, div_eq_mul_inv, mul_comm] using H

end CriticalCollapse.RrChainD
