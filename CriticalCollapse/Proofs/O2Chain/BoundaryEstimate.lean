module

public import CriticalCollapse.Proofs.O2Chain.BoundaryPowers
public import CriticalCollapse.Proofs.O2Chain.Boundary

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set

/-- Graph node O2-RI-L1 (RR-O2 §3.4): the radius quotient error is
controlled by the radius and outgoing-derivative differences when both
outgoing derivatives are at least one quarter. -/
theorem o2RiL1_quotientBound {r re d de : ℝ}
    (hd : (1 / 4 : ℝ) ≤ d) (hde : (1 / 4 : ℝ) ≤ de) :
    |re / de - r / d| ≤ 4 * |re - r| + 16 * |r| * |de - d| := by
  have hd0 : 0 < d := by linarith
  have hde0 : 0 < de := by linarith
  have hid : re / de - r / d = (re - r) / de - r * (de - d) / (de * d) := by
    field_simp
    ring
  rw [hid]
  calc
    _ ≤ |(re - r) / de| + |r * (de - d) / (de * d)| := abs_sub _ _
    _ = |re - r| / de + |r| * |de - d| / (de * d) := by
      rw [abs_div, abs_div, abs_mul, abs_of_pos hde0, abs_of_pos (mul_pos hde0 hd0)]
    _ ≤ 4 * |re - r| + 16 * |r| * |de - d| := by
      have hi : 1 / de ≤ 4 := (div_le_iff₀ hde0).mpr (by linarith)
      have hdd : (1 / 16 : ℝ) ≤ de * d := by
        calc
          1 / 16 = (1 / 4 : ℝ) * (1 / 4) := by norm_num
          _ ≤ de * d := mul_le_mul hde hd (by norm_num) hde0.le
      have hij : 1 / (de * d) ≤ 16 := (div_le_iff₀ (mul_pos hde0 hd0)).mpr (by linarith)
      have h1 := mul_le_mul_of_nonneg_left hi (abs_nonneg (re - r))
      have h2 := mul_le_mul_of_nonneg_left hij (mul_nonneg (abs_nonneg r) (abs_nonneg (de - d)))
      simp only [mul_one_div] at h1 h2
      nlinarith only [h1, h2]

/-- Graph node O2-RI-L1 (RR-O2 §3.4): the full numerical estimate for
both Raychaudhuri split terms, from the actual Region I first-jet bounds.
The fixed matching-coefficient comparison endpoints determine the common
constant before epsilon and the point. No scalar split bound is assumed. -/
theorem o2RiL1_splitBound
    {q θ lo hi B : ℝ} (hq : 0 < q) (hθ : 0 ≤ θ) (hlo : 0 < lo)
    (hB : 0 ≤ B) :
    ∃ C > 0, ∀ x y ε r re d de f fe : ℝ,
      0 < x → x ≤ 1 → 0 < y → 0 ≤ ε → ε ≤ 1 →
      lo * x ^ (q + 2) ≤ y → y ≤ hi * x ^ (q + 2) →
      (1 / 4 : ℝ) ≤ d → (1 / 4 : ℝ) ≤ de →
      |r| ≤ B * x → |re - r| ≤ B * ε * x ^ (3 : ℕ) →
      |de - d| ≤ B * ε * x ^ (2 : ℕ) * (x / y) ^ (q + 4 * θ) →
      |f| ≤ B * x ^ (-(1 / 2 : ℝ)) * y ^ (-(1 / 2 : ℝ)) →
      |fe| ≤ B * x ^ (-(1 / 2 : ℝ)) * y ^ (-(1 / 2 : ℝ)) →
      |fe - (1 - ε) * f| ≤ B * ε *
        (x ^ (q + 1) * y ^ (-q) + x ^ (1 + (q + 1) / 2 - q * (q + 1))) *
        (x / y) ^ (4 * θ) →
      |(re / de - r / d) * fe ^ 2 +
          (r / d) * (fe - (1 - ε) * f) * (fe + (1 - ε) * f)| ≤
        C * ε * x ^ (2 - q * (q + 1) - 4 * (q + 1) * θ) / y := by
  let R := max (lo ^ (-(q + 4 * θ))) (hi ^ (-(q + 4 * θ)))
  let S := max (lo ^ (1 / 2 - q - 4 * θ)) (hi ^ (1 / 2 - q - 4 * θ)) +
    max (lo ^ (1 / 2 - 4 * θ)) (hi ^ (1 / 2 - 4 * θ))
  have hR : 0 ≤ R := le_trans (Real.rpow_nonneg hlo.le _) (le_max_left _ _)
  have hS : 0 ≤ S := add_nonneg
    (le_trans (Real.rpow_nonneg hlo.le _) (le_max_left _ _))
    (le_trans (Real.rpow_nonneg hlo.le _) (le_max_left _ _))
  let C := 1 + 4 * B ^ 3 + 16 * B ^ 4 * R + 8 * B ^ 3 * S
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro x y ε r re d de f fe hx hx1 hy hε hε1 hyl hyh hd hde hr hδr hδd hf hfe hδf
  let β := 2 - q * (q + 1) - 4 * (q + 1) * θ
  let P := x ^ (-(1 / 2 : ℝ)) * y ^ (-(1 / 2 : ℝ))
  let F := x ^ (q + 1) * y ^ (-q) + x ^ (1 + (q + 1) / 2 - q * (q + 1))
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hP2 : P ^ 2 = 1 / (x * y) := by
    dsimp [P]
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul hx.le, ← Real.rpow_mul hy.le]
    norm_num [Real.rpow_neg_one, div_eq_mul_inv, mul_comm]
  have hf' : |f| ≤ B * P := by simpa only [P, mul_assoc] using hf
  have hfe' : |fe| ≤ B * P := by simpa only [P, mul_assoc] using hfe
  have hfe2 : fe ^ 2 ≤ B ^ 2 / (x * y) := by
    have hh : |fe| ^ 2 ≤ (B * P) ^ 2 := pow_le_pow_left₀ (abs_nonneg fe) hfe' 2
    simpa only [sq_abs, mul_pow, hP2, mul_one_div] using hh
  have hsum : |fe + (1 - ε) * f| ≤ 2 * B * P := by
    calc
      _ ≤ |fe| + |(1 - ε) * f| := abs_add_le _ _
      _ = |fe| + (1 - ε) * |f| := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - ε)]
      _ ≤ B * P + 1 * (B * P) := by gcongr; linarith
      _ = _ := by ring
  have hd0 : 0 < d := by linarith
  have hrd : |r / d| ≤ 4 * B * x := by
    rw [abs_div, abs_of_pos hd0]
    apply (div_le_iff₀ hd0).mpr
    have hh := mul_le_mul_of_nonneg_left hd (show 0 ≤ 4 * B * x by positivity)
    nlinarith only [hr, hh]
  have hquot := o2RiL1_quotientBound (r := r) (re := re) hd hde
  have hfirst : |(re / de - r / d) * fe ^ 2| ≤
      (4 * B ^ 3 + 16 * B ^ 4 * R) * ε * x ^ β / y := by
    have hexact :
        (4 * (B * ε * x ^ (3 : ℕ)) + 16 * (B * x) *
          (B * ε * x ^ (2 : ℕ) * (x / y) ^ (q + 4 * θ))) * (B ^ 2 / (x * y)) =
        (4 * B ^ 3 * ε * x ^ (2 : ℕ) +
          16 * B ^ 4 * ε * (x ^ (2 : ℕ) * (x / y) ^ (q + 4 * θ))) / y := by
      field_simp
    have hβ2 : β ≤ 2 := by dsimp [β]; nlinarith [mul_nonneg (by linarith : 0 ≤ q + 1) hθ]
    have hpow : x ^ (2 : ℕ) ≤ x ^ β := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hx hx1 hβ2
    have hrpow := o2RiL1_radiusPower (θ := θ) hx hy hlo hyl hyh
    calc
      _ = |re / de - r / d| * fe ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg fe)]
      _ ≤ (4 * |re - r| + 16 * |r| * |de - d|) * (B ^ 2 / (x * y)) := by
        exact mul_le_mul hquot hfe2 (sq_nonneg _) (by positivity)
      _ ≤ (4 * (B * ε * x ^ (3 : ℕ)) + 16 * (B * x) *
          (B * ε * x ^ (2 : ℕ) * (x / y) ^ (q + 4 * θ))) * (B ^ 2 / (x * y)) := by
        gcongr
      _ = _ := hexact
      _ ≤ (4 * B ^ 3 * ε * x ^ β + 16 * B ^ 4 * ε * (R * x ^ β)) / y := by
        exact div_le_div_of_nonneg_right (add_le_add
          (mul_le_mul_of_nonneg_left hpow (by positivity))
          (mul_le_mul_of_nonneg_left hrpow (by positivity))) hy.le
      _ = _ := by ring
  have hsecond : |(r / d) * (fe - (1 - ε) * f) * (fe + (1 - ε) * f)| ≤
      (8 * B ^ 3 * S) * ε * x ^ β / y := by
    have hfactor : x * P = x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) / y := by
      dsimp [P]
      have hxpow : x * x ^ (-(1 / 2 : ℝ)) = x ^ (1 / 2 : ℝ) := by
        calc
          _ = x ^ (1 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hx]; norm_num
      have hypow : y ^ (-(1 / 2 : ℝ)) = y ^ (1 / 2 : ℝ) / y := by
        calc
          _ = y ^ ((1 / 2 : ℝ) - 1) := by norm_num
          _ = _ := by rw [Real.rpow_sub hy, Real.rpow_one]
      rw [← mul_assoc, hxpow, hypow]
      ring
    have hscalar := o2RiL1_scalarPower (θ := θ) hx hx1 hy hlo hq hyl hyh
    calc
      _ = |r / d| * |fe - (1 - ε) * f| * |fe + (1 - ε) * f| := by
        rw [abs_mul, abs_mul]
      _ ≤ (4 * B * x) * (B * ε * F * (x / y) ^ (4 * θ)) * (2 * B * P) := by
        exact mul_le_mul (mul_le_mul hrd hδf (abs_nonneg _) (by positivity)) hsum
          (abs_nonneg _) (by positivity)
      _ = 8 * B ^ 3 * ε * ((x * P) * F * (x / y) ^ (4 * θ)) := by ring
      _ = 8 * B ^ 3 * ε *
          (x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) * F * (x / y) ^ (4 * θ)) / y := by
        rw [hfactor]
        ring
      _ ≤ 8 * B ^ 3 * ε * (S * x ^ β) / y := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hscalar (by positivity)) hy.le
      _ = _ := by ring
  calc
    _ ≤ |(re / de - r / d) * fe ^ 2| +
        |(r / d) * (fe - (1 - ε) * f) * (fe + (1 - ε) * f)| := abs_add_le _ _
    _ ≤ (4 * B ^ 3 + 16 * B ^ 4 * R) * ε * x ^ β / y +
        (8 * B ^ 3 * S) * ε * x ^ β / y := add_le_add hfirst hsecond
    _ ≤ C * ε * x ^ β / y := by
      have hnn : 0 ≤ ε * x ^ β / y := by positivity
      calc
        _ = (4 * B ^ 3 + 16 * B ^ 4 * R + 8 * B ^ 3 * S) * (ε * x ^ β / y) := by ring
        _ ≤ C * (ε * x ^ β / y) := by
          apply mul_le_mul_of_nonneg_right _ hnn
          dsimp [C]
          linarith
        _ = _ := by ring

end CriticalCollapse.O2Chain
