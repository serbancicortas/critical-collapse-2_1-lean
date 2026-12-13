module

public import CriticalCollapse.Proofs.Remainder.ChartWeights
public import CriticalCollapse.Proofs.Remainder.ExteriorIdentities

@[expose] public section
namespace CriticalCollapse.Remainder
open Set

/-- EXT-D2 (EXTE-CLOSE L244–246; review C2): all five terms of
the corrected Ray-V difference have the required second-radius weight.
The scalar correction has the positive sign. Constants precede the
scale, epsilon and derivative values. -/
theorem exterior_ray_scale (S D : ℝ) (hS : 0 ≤ S) (hD : 0 ≤ D) :
    ∃ K > 0, ∀ x β ε w ωE RV δω rV R r fE f df R2 : ℝ,
      0 < x → x ≤ 1 → 0 ≤ β → ε ∈ Icc 0 1 → ε ≤ w →
      |ωE| ≤ S*x^β → |RV| ≤ D*w*x^(β+1) → |δω| ≤ D*w*x^β →
      |rV| ≤ S*x^(β+1) → |R| ≤ D*w*x^(β+1) → |r| ≤ S*x →
      |fE| ≤ S*x^β → |f| ≤ S*x^β → |df| ≤ D*w*x^β →
      R2 = ωE*RV+δω*rV-R*fE^2-r*(fE+(1-ε)*f)*df+ε*(2-ε)*r*f^2 →
      |R2| ≤ K*w*x^(2*β+1) := by
  let K := 1+2*S*D+3*S^2*D+2*S^3
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro x β ε w ωE RV δω rV R r fE f df R2 hx hx1 hβ hε hew
    hω hRV hδω hrV hR hr hfE hf hdf he
  have hw : 0 ≤ w := hε.1.trans hew
  have het : |1-ε| ≤ 1 := by rw [abs_of_nonneg (by linarith only [hε.2])]; linarith only [hε.1]
  have ht : |ε*(2-ε)| ≤ 2*w := by
    rw [abs_of_nonneg (by nlinarith only [hε.1,hε.2] : 0 ≤ ε*(2-ε))]
    nlinarith only [hew,sq_nonneg ε]
  have hsum : |fE+(1-ε)*f| ≤ 2*S*x^β := by
    have H := abs_add_le fE ((1-ε)*f)
    have H1 : |(1-ε)*f| ≤ S*x^β := by
      rw [abs_mul]
      exact (mul_le_mul het hf (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
    linarith only [H,H1,hfE]
  have hr' : |r| ≤ S*x^(1:ℝ) := by simpa using hr
  have t1 : |ωE*RV| ≤ S*D*w*x^(2*β+1) := by
    convert weighted_mul hx hS (mul_nonneg hD hw) hω hRV using 1 <;> congr 1 <;> ring
  have t2 : |δω*rV| ≤ S*D*w*x^(2*β+1) := by
    convert weighted_mul hx (mul_nonneg hD hw) hS hδω hrV using 1 <;> congr 1 <;> ring
  have hfE2 := weighted_pow hx hS hfE 2
  have hf2 := weighted_pow hx hS hf 2
  have t3a : |R*fE^2| ≤ D*w*S^2*x^(3*β+1) := by
    convert weighted_mul hx (mul_nonneg hD hw) (sq_nonneg S) hR hfE2 using 1 <;> congr 1 <;> ring
  have t3 : |R*fE^2| ≤ S^2*D*w*x^(2*β+1) := by
    apply t3a.trans
    have H := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hx hx1 (show 2*β+1 ≤ 3*β+1 by linarith))
      (show 0 ≤ D*w*S^2 by positivity)
    convert H using 1 <;> ring
  have tp : |r*(fE+(1-ε)*f)| ≤ (S*(2*S))*x^(1+β) :=
    weighted_mul hx hS (by positivity) hr' hsum
  have t4 : |r*(fE+(1-ε)*f)*df| ≤ 2*S^2*D*w*x^(2*β+1) := by
    convert weighted_mul hx (by positivity : 0 ≤ S*(2*S)) (mul_nonneg hD hw) tp hdf using 1 <;> congr 1 <;> ring
  have tp5 := weighted_mul hx hS (sq_nonneg S) hr' hf2
  have t5 : |ε*(2-ε)*r*f^2| ≤ 2*S^3*w*x^(2*β+1) := by
    have ht' : |ε*(2-ε)| ≤ (2*w)*x^(0:ℝ) := by simpa using ht
    have H := weighted_mul hx (by positivity : 0 ≤ 2*w)
      (mul_nonneg hS (sq_nonneg S)) ht' tp5
    have he5 : (ε*(2-ε))*(r*f^2) = ε*(2-ε)*r*f^2 := by ring
    rw [he5] at H
    convert H using 1 <;> congr 1 <;> push_cast <;> ring
  rw [he]
  have H1 := abs_add_le (ωE*RV) (δω*rV)
  have H2 := abs_sub (ωE*RV+δω*rV) (R*fE^2)
  have H3 := abs_sub (ωE*RV+δω*rV-R*fE^2) (r*(fE+(1-ε)*f)*df)
  have H4 := abs_add_le (ωE*RV+δω*rV-R*fE^2-r*(fE+(1-ε)*f)*df) (ε*(2-ε)*r*f^2)
  dsimp only [K]
  nlinarith only [H1,H2,H3,H4,t1,t2,t3,t4,t5,
    show 0 ≤ w*x^(2*β+1) by positivity]

end CriticalCollapse.Remainder
