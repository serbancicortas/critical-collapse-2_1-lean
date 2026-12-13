module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.Phia285

/-- Graph node `R1F-T` (REGION-I-FOURTH L.252–261), helper.
Scale comparison used for the Faà di Bruno monomials of `R1F-T`
( L.259–260). -/
lemma scale_weight_compare {U V a b A B : ℝ} (hU : 0 < U) (hV : 0 < V)
    (hVU : V ≤ U) (ha : a ≤ A) (hsum : a + b = A + B) :
    U ^ a * V ^ b ≤ U ^ A * V ^ B := by
  have hratio : (V / U) ^ (A - a) ≤ 1 :=
    Real.rpow_le_one (by positivity) ((div_le_one hU).2 hVU) (sub_nonneg.mpr ha)
  have hid : U ^ a * V ^ b = (V / U) ^ (A - a) * (U ^ A * V ^ B) := by
    rw [Real.div_rpow hV.le hU.le, div_eq_mul_inv, ← Real.rpow_neg hU.le]
    have hu : U ^ (-(A - a)) * U ^ A = U ^ a := by rw [← Real.rpow_add hU]; congr 1; ring
    have hv : V ^ (A - a) * V ^ B = V ^ b := by rw [← Real.rpow_add hV]; congr 1; linarith only [hsum]
    calc
      U ^ a * V ^ b = (U ^ (-(A - a)) * U ^ A) * (V ^ (A - a) * V ^ B) := by rw [hu, hv]
      _ = _ := by ring
  rw [hid]
  exact (mul_le_mul_of_nonneg_right hratio (by positivity)).trans_eq (one_mul _)

/-- Graph node `R1F-T` (REGION-I-FOURTH L.252–261), helper.
Product estimate with the source Region I scale comparison
( L.259–260). -/
lemma scale_product {U V X Y C E a b d e A B : ℝ} (hU : 0 < U) (hV : 0 < V)
    (hVU : V ≤ U) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hX : |X| ≤ C * (U ^ a * V ^ b)) (hY : |Y| ≤ E * (U ^ d * V ^ e))
    (ha : a + d ≤ A) (hsum : (a + d) + (b + e) = A + B) :
    |X * Y| ≤ (C * E) * (U ^ A * V ^ B) := by
  rw [abs_mul]
  calc
    |X| * |Y| ≤ (C * (U ^ a * V ^ b)) * (E * (U ^ d * V ^ e)) :=
      mul_le_mul hX hY (abs_nonneg _) (by positivity)
    _ = (C * E) * (U ^ (a + d) * V ^ (b + e)) := by
      rw [Real.rpow_add hU, Real.rpow_add hV]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (scale_weight_compare hU hV hVU ha hsum) (by positivity)

/-- Graph node `R1F-T` (REGION-I-FOURTH L.252–261), helper.
A power of a scale estimate, for the finite monomials in `R1F-T`(d,e). -/
lemma scale_power {U V X C a b : ℝ} (hU : 0 < U) (hV : 0 < V)
    (_hC : 0 ≤ C) (hX : |X| ≤ C * (U ^ a * V ^ b)) (m : ℕ) :
    |X ^ m| ≤ C ^ m * (U ^ (a * m) * V ^ (b * m)) := by
  rw [abs_pow]
  calc
    |X| ^ m ≤ (C * (U ^ a * V ^ b)) ^ m := pow_le_pow_left₀ (abs_nonneg _) hX m
    _ = _ := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (U ^ a), ← Real.rpow_mul hU.le,
        ← Real.rpow_natCast (V ^ b), ← Real.rpow_mul hV.le]

end CriticalCollapse.Phia285
