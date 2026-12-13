module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.RiiEps

/-- Graph node RIIE2-M (review C4):
the weighted quotient split, with the cap on the denominator allocation explicit.
Here t is the absolute outgoing coordinate and U the absolute incoming coordinate. -/
theorem weighted_quotient_split {U t h d p q k s : ℝ}
    (hU : 0 < U) (ht : 0 < t) (ht1 : t ≤ 1)
    (hs : 0 ≤ s) (hsk : s ≤ k) (hsp : d * s ≤ p - 1/2) :
    t ^ p * U ^ q / (U ^ h + t ^ d) ^ k ≤
      t ^ ((1 : ℝ)/2) * U ^ (q - (k-s)*h) := by
  have hA : 0 < U ^ h := Real.rpow_pos_of_pos hU _
  have hB : 0 < t ^ d := Real.rpow_pos_of_pos ht _
  have hsum : 0 < U ^ h + t ^ d := add_pos hA hB
  have hden : (U ^ h) ^ (k-s) * (t ^ d) ^ s ≤ (U ^ h + t ^ d) ^ k := by
    calc
      _ ≤ (U ^ h + t ^ d) ^ (k-s) * (U ^ h + t ^ d) ^ s := by
        gcongr
        · linarith
        · linarith
      _ = _ := by rw [← Real.rpow_add hsum]; congr 1; ring
  have hexact : t ^ p * U ^ q / ((U ^ h) ^ (k-s) * (t ^ d) ^ s) =
      t ^ (p-d*s) * U ^ (q-(k-s)*h) := by
    rw [← Real.rpow_mul hU.le, ← Real.rpow_mul ht.le, mul_comm h (k-s),
      Real.rpow_sub ht, Real.rpow_sub hU]
    ring
  calc
    _ ≤ t ^ p * U ^ q / ((U ^ h) ^ (k-s) * (t ^ d) ^ s) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = t ^ (p-d*s) * U ^ (q-(k-s)*h) := hexact
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)) (by positivity)

/-- Graph node RIIE2-M (review C4): the quotient split also includes w=0,
where both sides vanish. The cap and the half-power lower bound are retained. -/
theorem weighted_quotient_split_closed {U t h d p q k s : ℝ}
    (hU : 0 < U) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hp : (1/2 : ℝ) ≤ p)
    (hs : 0 ≤ s) (hsk : s ≤ k) (hsp : d*s ≤ p-1/2) :
    t ^ p * U ^ q / (U ^ h + t ^ d) ^ k ≤
      t ^ ((1 : ℝ)/2) * U ^ (q-(k-s)*h) := by
  rcases eq_or_lt_of_le ht with ht0 | ht0
  · rw [← ht0]
    simp [Real.zero_rpow (show p ≠ 0 by linarith)]
  · exact weighted_quotient_split hU ht0 ht1 hs hsk hsp

/-- Source C4: the positive-w exponent cost for
the j-th scalar radial derivative after capped quotient splitting. -/
noncomputable def radialCost (n j : ℝ) : ℝ :=
  (3-1/(2*n))*(j-(n-j-1/2)/(2*n-1))+1/2

/-- Graph node RIIE2-M ( C4): the exact scalar
costs at n=4, proved as uniform upper bounds for every real n≥4. -/
theorem radial_cost_bounds {n : ℝ} (hn : 4 ≤ n) :
    radialCost n 1 ≤ 263/112 ∧ radialCost n 2 ≤ 631/112 ∧
    radialCost n 3 ≤ 999/112 := by
  have hn0 : 0 < n := by linarith
  have hn2 : 0 < 2*n-1 := by linarith
  have hd : 0 < 112*n*(2*n-1) := by positivity
  have h1 : 263/112-radialCost n 1 = (n-4)*(78*n-7)/(112*n*(2*n-1)) := by
    unfold radialCost
    field_simp
    ring
  have h2 : 631/112-radialCost n 2 = (n-4)*(142*n-7)/(112*n*(2*n-1)) := by
    unfold radialCost
    field_simp
    ring
  have h3 : 999/112-radialCost n 3 = (n-4)*(206*n-7)/(112*n*(2*n-1)) := by
    unfold radialCost
    field_simp
    ring
  have hp1 : 0 ≤ (n-4)*(78*n-7)/(112*n*(2*n-1)) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) hd.le
  have hp2 : 0 ≤ (n-4)*(142*n-7)/(112*n*(2*n-1)) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) hd.le
  have hp3 : 0 ≤ (n-4)*(206*n-7)/(112*n*(2*n-1)) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) hd.le
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Graph node RIIE2-M ( C4): the six corrected
gamma-third monomial costs, and both nphi costs, leave a strict margin to 20. -/
theorem bondi_cost_margins :
    (733/56 : ℝ) < 20 ∧ (291/28 : ℝ) < 20 ∧ (355/28 : ℝ) < 20 ∧
    (559/56 : ℝ) < 20 ∧ (687/56 : ℝ) < 20 ∧
    (1111/112 : ℝ) < 20 ∧ (901/112 : ℝ) < 20 := by norm_num

/-- Graph node RIIE1-D2SHARP ( C-AQ):
the saturated retained-weight exponent is at most 377/64 for every real n≥4. -/
theorem saturated_exponent {n : ℝ} (hn : 4 ≤ n) :
    5 + 15/(4*n) - 3/(4*n^2) ≤ 377/64 := by
  have hn0 : 0 < n := by linarith
  have hid : 377/64 - (5 + 15/(4*n) - 3/(4*n^2)) =
      (n-4)*(57*n-12)/(64*n^2) := by field_simp; ring
  have hnonneg : 0 ≤ (n-4)*(57*n-12)/(64*n^2) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  linarith

/-- Graph node RIIE1-D2SHARP ( C-AQ):
the nonsaturated exponent is at most 327/56 over the full background parameter range. -/
theorem nonsaturated_exponent {a : ℝ} (ha : (7/8 : ℝ) ≤ a) :
    1 + 5/a - a ≤ 327/56 := by
  have ha0 : 0 < a := by linarith
  have hid : 327/56 - (1+5/a-a) = (a-7/8)*(a+40/7)/a := by
    field_simp; ring
  have hnonneg : 0 ≤ (a-7/8)*(a+40/7)/a := by positivity
  linarith

/-- Graph node RIIE1-D2SHARP ( C-AQ):
both retained exponents leave a strictly positive margin to 25/4. -/
theorem retained_exponent_margins :
    (25/4 : ℝ) - 377/64 = 23/64 ∧
    (25/4 : ℝ) - 327/56 = 23/56 ∧
    (0 : ℝ) < 23/64 ∧ (0 : ℝ) < 23/56 := by norm_num

/-- Graph node RIIE1-BD ( C-AQ): the sharp 25/4
V-remainder times the first-order gamma-r-phi factor fits the printed exponent 10. -/
theorem sharp_remainder_product {U W eps A C F D : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 ≤ W) (heps : 0 ≤ eps)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hF : |F| ≤ A * U ^ (-(7/2 : ℝ)))
    (hD : |D| ≤ C * eps * W * U ^ (-(25/4 : ℝ))) :
    |F * D| ≤ (A*C) * eps * W * U ^ (-(10 : ℝ)) := by
  have hpow : U ^ (-(7/2 : ℝ)) * U ^ (-(25/4 : ℝ)) = U ^ (-(39/4 : ℝ)) := by
    rw [← Real.rpow_add hU]; congr 1; norm_num
  have hmono : U ^ (-(39/4 : ℝ)) ≤ U ^ (-(10 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hU hU1 (by norm_num)
  calc
    |F * D| = |F| * |D| := abs_mul _ _
    _ ≤ (A * U ^ (-(7/2 : ℝ))) * (C*eps*W*U ^ (-(25/4 : ℝ))) :=
      mul_le_mul hF hD (abs_nonneg _) (by positivity)
    _ = (A*C)*eps*W*U ^ (-(39/4 : ℝ)) := by rw [← hpow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmono (by positivity)

end CriticalCollapse.RiiEps
