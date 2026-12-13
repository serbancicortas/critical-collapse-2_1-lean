module

public import CriticalCollapse.Proofs.Cxt273.InverseFourth

@[expose] public section
namespace CriticalCollapse.Cxt273
open Set DoubleNull YClass

/-- Graph node C3-UPG#restart-datum, quantitative inverse-chart
step: the inverse fourth jet is affine in
the original fourth-jet cap. Its coefficients depend only on the
positive slope bound and the C3 cap, the source second-order gauge data.
All jets are taken within the closed source and image intervals. -/
theorem inverse_fourth_bound {b d c H T : ℝ} {f g : ℝ → ℝ}
    (hb : 0 < b) (hd : 0 < d) (hc : 0 < c)
    (h : IsIncrDiffeoOn 4 f g (Icc 0 b) (Icc 0 d))
    (hcap : ∀ x ∈ Icc 0 b, c ≤ derivWithin f (Icc 0 b) x ∧
      |iteratedDerivWithin 2 f (Icc 0 b) x| ≤ H ∧
      |iteratedDerivWithin 3 f (Icc 0 b) x| ≤ H ∧
      |iteratedDerivWithin 4 f (Icc 0 b) x| ≤ T) :
    ∀ x ∈ Icc 0 d, |iteratedDerivWithin 4 g (Icc 0 d) x| ≤
      c⁻¹^5*T+10*H^2*c⁻¹^6+15*H^3*c⁻¹^7 := by
  have hH : 0 ≤ H := (abs_nonneg _).trans (hcap 0 ⟨le_rfl,hb.le⟩).2.1
  have hT : 0 ≤ T := (abs_nonneg _).trans (hcap 0 ⟨le_rfl,hb.le⟩).2.2.2
  intro x hx
  let p := derivWithin f (Icc 0 b) (g x)
  let s := iteratedDerivWithin 2 f (Icc 0 b) (g x)
  let q := iteratedDerivWithin 3 f (Icc 0 b) (g x)
  let z := iteratedDerivWithin 4 f (Icc 0 b) (g x)
  have hbounds := hcap (g x) (h.mapsTo_inv hx)
  have hp : 0 < p := hc.trans_le hbounds.1
  have hi : p⁻¹ ≤ c⁻¹ := (inv_le_inv₀ hp hc).mpr hbounds.1
  have hs : |s| ≤ H := hbounds.2.1
  have hq : |q| ≤ H := hbounds.2.2.1
  have hz : |z| ≤ T := hbounds.2.2.2
  rw [inverse_fourth_formula hb hd h x hx]
  change |-z*p⁻¹^5+10*s*q*p⁻¹^6-15*s^3*p⁻¹^7| ≤ _
  calc _ ≤ |z| * p⁻¹^5+10*|s| * |q| * p⁻¹^6+15*|s|^3*p⁻¹^7 := by
          calc _ ≤ |-z*p⁻¹^5+10*s*q*p⁻¹^6|+|15*s^3*p⁻¹^7| := abs_sub _ _
               _ ≤ |-z*p⁻¹^5|+|10*s*q*p⁻¹^6|+|15*s^3*p⁻¹^7| :=
                 add_le_add (abs_add_le _ _) le_rfl
               _ = _ := by simp only [abs_mul,abs_neg,abs_pow,abs_of_pos hp,abs_inv]; norm_num
       _ ≤ T*c⁻¹^5+10*H*H*c⁻¹^6+15*H^3*c⁻¹^7 := by gcongr
       _ = _ := by ring

/-- Graph node C3-UPG#restart-datum, low-order inverse-chart
cap: the C3 inverse norm is controlled
entirely by the positive slope bound and the original C3 cap. No
fourth derivative bound enters these coefficients. -/
theorem inverse_ckNorm_three_bound {b d c H : ℝ} {f g : ℝ → ℝ}
    (hb : 0 < b) (hc : 0 < c)
    (h : IsIncrDiffeoOn 3 f g (Icc 0 b) (Icc 0 d))
    (hcap : ∀ x ∈ Icc 0 b, c ≤ derivWithin f (Icc 0 b) x ∧
      |iteratedDerivWithin 2 f (Icc 0 b) x| ≤ H ∧
      |iteratedDerivWithin 3 f (Icc 0 b) x| ≤ H) :
    ckNorm 3 d g ≤ b+c⁻¹+H*c⁻¹^3+H*c⁻¹^4+3*H^2*c⁻¹^5 := by
  have hH : 0 ≤ H := (abs_nonneg _).trans (hcap 0 ⟨le_rfl,hb.le⟩).2.1
  let B := b+c⁻¹+H*c⁻¹^3+H*c⁻¹^4+3*H^2*c⁻¹^5
  have hci : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  have ha : 0 ≤ H*c⁻¹^3 := by positivity
  have hb' : 0 ≤ H*c⁻¹^4 := by positivity
  have hc' : 0 ≤ 3*H^2*c⁻¹^5 := by positivity
  have h0 : b ≤ B := by dsimp [B]; linarith only [hci,ha,hb',hc']
  have h1 : c⁻¹ ≤ B := by dsimp [B]; linarith only [hb,ha,hb',hc']
  have h2 : H*c⁻¹^3 ≤ B := by dsimp [B]; linarith only [hb,hci,hb',hc']
  have h3 : H*c⁻¹^4+3*H^2*c⁻¹^5 ≤ B := by dsimp [B]; linarith only [hb,hci,ha]
  apply ckNorm_le (hb.le.trans h0)
  intro j hj x hx
  have hm := h.mapsTo_inv hx
  let p := derivWithin f (Icc 0 b) (g x)
  let s := iteratedDerivWithin 2 f (Icc 0 b) (g x)
  let q := iteratedDerivWithin 3 f (Icc 0 b) (g x)
  have hbounds := hcap (g x) hm
  have hp : 0 < p := hc.trans_le hbounds.1
  have hi : p⁻¹ ≤ c⁻¹ := (inv_le_inv₀ hp hc).mpr hbounds.1
  have hs : |s| ≤ H := hbounds.2.1
  have hq : |q| ≤ H := hbounds.2.2
  have he := Inv.gtCtInvp_inverseDerivativeFormulas h (g x) hm
  rw [h.rightInvOn hx] at he
  interval_cases j
  · simpa only [iteratedDerivWithin_zero,abs_of_nonneg hm.1] using hm.2.trans h0
  · rw [iteratedDerivWithin_one,h.derivWithin_inv_eq (by norm_num) hx]
    exact (by simpa only [abs_inv,abs_of_pos hp] using hi : |p⁻¹| ≤ c⁻¹).trans h1
  · rw [he.1]
    change |-s/p^3| ≤ B
    calc _ = |s| * p⁻¹^3 := by rw [abs_div,abs_neg,abs_pow,abs_of_pos hp,div_eq_mul_inv,inv_pow]
         _ ≤ H*c⁻¹^3 := by gcongr
         _ ≤ B := h2
  · rw [he.2]
    change |-q/p^4+3*s^2/p^5| ≤ B
    calc _ ≤ |q| * p⁻¹^4+3*|s|^2*p⁻¹^5 := by
          calc _ ≤ |-q/p^4|+|3*s^2/p^5| := abs_add_le _ _
               _ = _ := by simp only [div_eq_mul_inv,inv_pow,abs_mul,abs_neg,abs_pow,abs_inv,abs_of_pos hp]; norm_num
         _ ≤ H*c⁻¹^4+3*H^2*c⁻¹^5 := by gcongr
         _ ≤ B := h3

/-- Graph node C3-UPG#restart-datum, the actual H4 input for
C3-Y2cube: the interval supremum of the
fourth inverse jet has the same affine bound. -/
theorem inverse_fourth_supNorm_bound {b d c H T : ℝ} {f g : ℝ → ℝ}
    (hb : 0 < b) (hd : 0 < d) (hc : 0 < c)
    (h : IsIncrDiffeoOn 4 f g (Icc 0 b) (Icc 0 d))
    (hcap : ∀ x ∈ Icc 0 b, c ≤ derivWithin f (Icc 0 b) x ∧
      |iteratedDerivWithin 2 f (Icc 0 b) x| ≤ H ∧
      |iteratedDerivWithin 3 f (Icc 0 b) x| ≤ H ∧
      |iteratedDerivWithin 4 f (Icc 0 b) x| ≤ T) :
    supNorm d (iteratedDerivWithin 4 g (Icc 0 d)) ≤
      c⁻¹^5*T+10*H^2*c⁻¹^6+15*H^3*c⁻¹^7 := by
  have hT : 0 ≤ T := (abs_nonneg _).trans (hcap 0 ⟨le_rfl,hb.le⟩).2.2.2
  have hH : 0 ≤ H := (abs_nonneg _).trans (hcap 0 ⟨le_rfl,hb.le⟩).2.1
  unfold supNorm
  apply Real.sSup_le _ (by positivity)
  rintro _ ⟨x,hx,rfl⟩
  exact inverse_fourth_bound hb hd hc h hcap x hx

end CriticalCollapse.Cxt273
