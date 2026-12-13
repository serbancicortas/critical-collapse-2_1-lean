module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripScalarVertical
public import CriticalCollapse.Proofs.MiscBGB.FirstStripScalarPropagation

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set MeasureTheory intervalIntegral

/-- First-strip scalar transport (II-F-CLOSE §4.5, equation (4.5.5)).
Combine the matching datum with the six integrated bulk profiles.
In the resulting bound the matching logarithm multiplies the
outgoing profile only. -/
theorem iifPhi_P_incoming_variation
    {s U a theta eps W Y ell Z g G L M D K : ℝ} {r P dF : ℝ → ℝ}
    (hs : 0 < s) (hsU : s ≤ U) (hU1 : U ≤ 1)
    (ha : 7/8 ≤ a) (ht : 0 ≤ theta) (ht8 : theta ≤ 1/8)
    (he : 0 ≤ eps) (hEll : 1 ≤ ell)
    (hZ : 0 ≤ Z) (hW : 0 ≤ W) (hY : 0 ≤ Y)
    (hg : 0 ≤ g) (hG : 1/2 + theta ≤ G)
    (hL : 0 < L) (hM : 0 ≤ M) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hWidthUpper : Y ≤ W * Z * U ^ g) (hWidthLower : Y ≤ W * Z * s ^ G)
    (hLower : L * U ^ (1 / 2 : ℝ) ≤ Real.sqrt (r U))
    (hUpper : Real.sqrt (r s) ≤ M * s ^ (1 / 2 : ℝ))
    (hCont : ContinuousOn (fun t => Real.sqrt (r t) * P t) (Icc s U))
    (hDeriv : ∀ x ∈ Ioo s U, HasDerivWithinAt
      (fun t => Real.sqrt (r t) * P t) (dF x) (Ioi x) x)
    (hInt : IntervalIntegrable dF volume s U)
    (hData : |P s| ≤ D * eps *
      (s ^ (a + 1 - 2 * theta) + ell * W * s ^ (-1 / 2 : ℝ))) :
    let q := (a - 1) / 2 - 2 * theta
    let bulk := fun x : ℝ => (x ^ (a + 3 / 2 + q) + Y * x ^ (q - 1 / 2)) +
        (W * x ^ (a - theta) + x ^ (2*a + 3 / 2 - theta) +
          x ^ (a + 1 / 2 - theta) + Y * x ^ (-(3 / 2) - theta))
    (∀ x ∈ Icc s U, |dF x| ≤ K * eps * bulk x) →
    |P U| ≤ L⁻¹ * (M * D +
      K * ((a+5/2+q)⁻¹ + Z*(q+1/2)⁻¹ + (a+1-theta)⁻¹ +
        (2*a+5/2-theta)⁻¹ + (a+3/2-theta)⁻¹ + Z*(1/2+theta)⁻¹)) *
      eps * (U ^ (a + 1 - 2 * theta) + ell * W * U ^ (-1 / 2 : ℝ)) := by
  intro q bulk hForce
  have hU := hs.trans_le hsU
  let target := U ^ (a + 1 - 2 * theta) + ell * W * U ^ (-1 / 2 : ℝ)
  let C := (a+5/2+q)⁻¹ + Z*(q+1/2)⁻¹ + (a+1-theta)⁻¹ +
        (2*a+5/2-theta)⁻¹ + (a+3/2-theta)⁻¹ + Z*(1/2+theta)⁻¹
  have hq : -1/2 < q := by dsimp [q]; linarith only [ha,ht8]
  have hC₁ : 0 < a+5/2+q := by linarith only [ha,hq]
  have hC₂ : 0 < q+1/2 := by linarith only [hq]
  have hC₃ : 0 < a+1-theta := by linarith only [ha,ht8]
  have hC₄ : 0 < 2*a+5/2-theta := by linarith only [ha,ht8]
  have hC₅ : 0 < a+3/2-theta := by linarith only [ha,ht8]
  have hC₆ : 0 < 1/2+theta := by linarith only [ht]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcont (d : ℝ) : ContinuousOn (fun x : ℝ => x ^ d) (Icc s U) :=
    firstStrip_continuousOn_rpow hs
  have hcontBulk : ContinuousOn bulk (Icc s U) :=
    ((hcont _).add ((hcont _).const_mul Y)).add
      (((((hcont _).const_mul W).add (hcont _)).add (hcont _)).add ((hcont _).const_mul Y))
  have hBulk := iifPhi_P_bulk_profiles hs hsU hU1 ha ht ht8 hZ hW hY hg hG hWidthUpper hWidthLower
  change U ^ (-1/2:ℝ) * (∫ x in s..U, bulk x) ≤ C *
    (U ^ (a+1-theta) + W * U ^ (-1/2:ℝ)) at hBulk
  have hTarget : U ^ (a+1-theta) + W * U ^ (-1/2:ℝ) ≤ target := by
    apply add_le_add
    · exact Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith only [ht])
    · exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hW hEll) (by positivity)
  have hIntBound : (∫ x in s..U, |dF x|) ≤ K * eps * ∫ x in s..U, bulk x := by
    rw [← intervalIntegral.integral_const_mul]
    exact integral_mono_on hsU hInt.abs (((hcontBulk.const_mul _).intervalIntegrable_of_Icc hsU)) hForce
  have hBulk' : U ^ (-1/2:ℝ) * (∫ x in s..U, |dF x|) ≤ K * eps * (C * target) := by
    calc
      _ ≤ U ^ (-1/2:ℝ) * (K * eps * ∫ x in s..U, bulk x) :=
        mul_le_mul_of_nonneg_left hIntBound (by positivity)
      _ = K * eps * (U ^ (-1/2:ℝ) * ∫ x in s..U, bulk x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hBulk.trans (mul_le_mul_of_nonneg_left hTarget hC)) (mul_nonneg hK he)
  have hData' := iifPhi_P_curve_propagation hs hsU he hD
    (show 0 ≤ a+1-2*theta by linarith only [ha,ht8]) hData
  have hData'' : M * (U ^ (-1/2:ℝ) * s ^ (1/2:ℝ)) * |P s| ≤ M * (D * eps * target) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hData' hM
  apply (firstStrip_scalar_propagation_right hsU hU hL hLower hUpper hCont hDeriv hInt).trans
  calc
    _ ≤ L⁻¹ * (M * (D * eps * target) + K * eps * (C * target)) :=
      mul_le_mul_of_nonneg_left (add_le_add hData'' hBulk') (inv_nonneg.mpr hL.le)
    _ = _ := by change _ = L⁻¹ * (M * D + K * C) * eps * target; ring

end CriticalCollapse.MiscBGB
