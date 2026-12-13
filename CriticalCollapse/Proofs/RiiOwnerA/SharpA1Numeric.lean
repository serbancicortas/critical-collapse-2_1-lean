module

public import CriticalCollapse.Proofs.Riia291.Exponents
public import CriticalCollapse.Proofs.Riia291.Smallness

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Riia291

/-- Graph node P:main-proposition-region-ii#improve-A1-dV-energy
(RII-MAIN-GAPS §6.3 absorption refinement): keeping the actual energy in
the Fa Cauchy--Schwarz term gives the boundary exponent itself. The cutoff
and constant precede the sign of c and the exponent encoding that energy. -/
theorem sharpA1_absorption (n : ℕ) (hn : 4 ≤ n) (B H : ℝ) (hB : 0 ≤ B) (hH : 0 < H) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ x d E : ℝ, 0 < x → x ≤ U → E = x ^ d →
      E ≤ B * x ^ (2 + (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)) +
        H * (x ^ ((d + delta2 n + c ^ 2 + 5 - alphaC c) / 2) +
          x ^ ((d + delta2 n + c ^ 2 + 1 + alphaC c) / 2) +
          x ^ (d / 2 + 1 + (4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2)) +
          x ^ (d + c ^ 2 + 1) +
          x ^ ((d + 3 * c ^ 2 + alphaC c + 1) / 2) +
          x ^ ((d + delta2 n + c ^ 2 + 5 - alphaC c) / 2) +
          x ^ ((d + 4 + 2 * c ^ 2 - alphaC c) / 2)) →
      E ≤ C * x ^ (2 + (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)) := by
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := div_pos (by linarith) (by positivity)
  obtain ⟨U0, hU0, H0⟩ := power_absorb (a := 0) (b := q + 1) (by linarith) hH
    (by norm_num : (0 : ℝ) < 1 / 2)
  let C := 1 + 4 * B + 144 * H ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨min 1 U0, lt_min one_pos hU0, C, hC, ?_⟩
  intro c hc x d E hx hxU hEd hE
  have hx1 : x ≤ 1 := hxU.trans (min_le_left _ _)
  let m : ℝ := (4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2)
  let p : ℝ := 2 + (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)
  let Y := x ^ (d / 2)
  let Z := x ^ (p / 2)
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hYSq : Y ^ 2 = x ^ d := by
    dsimp [Y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    congr 1; ring
  have hZSq : Z ^ 2 = x ^ p := by
    dsimp [Z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    congr 1; ring
  have hp2 : p / 2 = 1 + m := by dsimp [p, m]; ring
  have hm : m < 1 / 4 := by
    dsimp [m]
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * (n : ℝ) ^ 2)).2
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have hc0 : 7 / 8 ≤ c ^ 2 := by rw [hc, le_div_iff₀ (by positivity)]; linarith
  have hc1 : c ^ 2 < 1 := by rw [hc, div_lt_one (by positivity)]; linarith
  have hαlo : 3 / 2 < alphaC c := by dsimp [alphaC]; nlinarith
  have hαhi : alphaC c < 2 := by
    dsimp [alphaC]
    nlinarith [mul_pos (show 0 < 1 - c ^ 2 by linarith) (show 0 < c ^ 2 + 2 by positivity)]
  have hδ : 0 < delta2 n := (choiceDelta_parameters hn hc).2.2.1
  have hp1 : p / 2 ≤ (delta2 n + c ^ 2 + 5 - alphaC c) / 2 := by rw [hp2]; linarith
  have hp2' : p / 2 ≤ (delta2 n + c ^ 2 + 1 + alphaC c) / 2 := by rw [hp2]; linarith
  have hp3 : p / 2 ≤ (3 * c ^ 2 + alphaC c + 1) / 2 := by rw [hp2]; linarith
  have hp4 : p / 2 ≤ (4 + 2 * c ^ 2 - alphaC c) / 2 := by rw [hp2]; linarith
  have hpower (a : ℝ) (ha : p / 2 ≤ a / 2) : x ^ ((d + a) / 2) ≤ Y * Z := by
    calc
      _ = Y * x ^ (a / 2) := by dsimp [Y]; rw [← Real.rpow_add hx]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx hx1 ha) hY
  have h1 : x ^ ((d + delta2 n + c ^ 2 + 5 - alphaC c) / 2) ≤ Y * Z := by
    convert hpower (delta2 n + c ^ 2 + 5 - alphaC c) hp1 using 1 <;> congr 1 <;> ring
  have h2 : x ^ ((d + delta2 n + c ^ 2 + 1 + alphaC c) / 2) ≤ Y * Z := by
    convert hpower (delta2 n + c ^ 2 + 1 + alphaC c) hp2' using 1 <;> congr 1 <;> ring
  have h3 : x ^ (d / 2 + 1 + (4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2)) = Y * Z := by
    dsimp only [Y, Z]
    rw [← Real.rpow_add hx, hp2]
    congr 1; dsimp [m]; ring
  have h4 : x ^ (d + c ^ 2 + 1) = Y ^ 2 * x ^ (c ^ 2 + 1) := by
    rw [hYSq, ← Real.rpow_add hx]; congr 1; ring
  have h5 : x ^ ((d + 3 * c ^ 2 + alphaC c + 1) / 2) ≤ Y * Z := by
    convert hpower (3 * c ^ 2 + alphaC c + 1) hp3 using 1 <;> congr 1 <;> ring
  have h7 : x ^ ((d + 4 + 2 * c ^ 2 - alphaC c) / 2) ≤ Y * Z := by
    convert hpower (4 + 2 * c ^ 2 - alphaC c) hp4 using 1 <;> congr 1 <;> ring
  have hsmall : H * x ^ (c ^ 2 + 1) ≤ 1 / 2 := by
    simpa only [hc, Real.rpow_zero, mul_one] using H0 x hx (hxU.trans (min_le_right _ _))
  have hE' : Y ^ 2 ≤ B * Z ^ 2 + H * (6 * (Y * Z) + Y ^ 2 * x ^ (c ^ 2 + 1)) := by
    rw [hEd, ← hYSq] at hE
    change Y ^ 2 ≤ B * x ^ p + _ at hE
    rw [← hZSq, h3, h4] at hE
    have hs : x ^ ((d + delta2 n + c ^ 2 + 5 - alphaC c) / 2) +
        x ^ ((d + delta2 n + c ^ 2 + 1 + alphaC c) / 2) + Y * Z +
        Y ^ 2 * x ^ (c ^ 2 + 1) + x ^ ((d + 3 * c ^ 2 + alphaC c + 1) / 2) +
        x ^ ((d + delta2 n + c ^ 2 + 5 - alphaC c) / 2) +
        x ^ ((d + 4 + 2 * c ^ 2 - alphaC c) / 2) ≤ 6 * (Y * Z) + Y ^ 2 * x ^ (c ^ 2 + 1) := by
      linarith only [h1, h2, h5, h7]
    nlinarith only [hE, mul_le_mul_of_nonneg_left hs hH.le]
  have hE'' : Y ^ 2 ≤ B * Z ^ 2 + 6 * H * Y * Z + (1 / 2) * Y ^ 2 := by
    nlinarith only [hE', mul_le_mul_of_nonneg_right hsmall (sq_nonneg Y)]
  have hYoung := sq_nonneg (Y / 2 - 6 * H * Z)
  have hbound : Y ^ 2 ≤ (4 * B + 144 * H ^ 2) * Z ^ 2 := by nlinarith only [hE'', hYoung]
  rw [hEd, ← hYSq, ← hZSq]
  exact hbound.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (sq_nonneg Z))

end CriticalCollapse.RiiOwnerA
