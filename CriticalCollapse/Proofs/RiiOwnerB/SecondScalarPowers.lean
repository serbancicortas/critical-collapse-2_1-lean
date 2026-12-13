module

public import CriticalCollapse.Proofs.RiiOwnerB.CurvePowers

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

/-- Graph node RII-D2PHI (RII-MAIN-GAPS §7.2, integrated T2/T3): the
mixed source powers obey the required two-term estimate by an ordinary
square inequality, uniformly on 0<m≤X≤1. -/
theorem secondScalar_mixed_powers {X m Y q N : ℝ}
    (hm : 0 < m) (hmX : m ≤ X) (hX1 : X ≤ 1) (hY : 0 < Y) :
    Y ^ (N - 1) * m ^ (-(1 / 2) : ℝ) * X ^ (q + 3 / 2) ≤
        X ^ (2 * q + 5 / 2) + Y ^ (2 * N - 2) * m ^ (-1 : ℝ) ∧
      Y ^ (N - 1) * X ^ (q + 1) ≤
        X ^ (2 * q + 5 / 2) + Y ^ (2 * N - 2) * m ^ (-1 : ℝ) := by
  have hX : 0 < X := hm.trans_le hmX
  let A := X ^ (q + 5 / 4)
  let B := Y ^ (N - 1) * m ^ (-(1 / 2) : ℝ)
  have hA : A ^ 2 = X ^ (2 * q + 5 / 2) := by
    dsimp [A]
    rw [pow_two, ← Real.rpow_add hX]
    congr 1
    ring
  have hB : B ^ 2 = Y ^ (2 * N - 2) * m ^ (-1 : ℝ) := by
    dsimp [B]
    rw [mul_pow, pow_two, pow_two, ← Real.rpow_add hY, ← Real.rpow_add hm]
    congr 1 <;> congr 1 <;> ring
  have hAB : A * B ≤ X ^ (2 * q + 5 / 2) + Y ^ (2 * N - 2) * m ^ (-1 : ℝ) := by
    nlinarith [sq_nonneg (A - B), sq_nonneg A, sq_nonneg B]
  have hpow : X ^ (q + 3 / 2) ≤ A :=
    Real.rpow_le_rpow_of_exponent_ge hX hX1 (by linarith)
  have H₁ : B * X ^ (q + 3 / 2) ≤ _ :=
    (mul_le_mul_of_nonneg_left hpow (by dsimp [B]; positivity)).trans (by simpa only [mul_comm B] using hAB)
  refine ⟨H₁, ?_⟩
  have hroot : m ^ (1 / 2 : ℝ) ≤ X ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hm.le hmX (by norm_num)
  have he : Y ^ (N - 1) * X ^ (q + 1) =
      B * m ^ (1 / 2 : ℝ) * X ^ (q + 1) := by
    dsimp [B]
    rw [mul_assoc (Y ^ (N - 1)), ← Real.rpow_add hm]
    norm_num
  rw [he]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hroot (by dsimp [B]; positivity)) (by positivity)).trans
  convert H₁ using 1
  rw [mul_assoc, ← Real.rpow_add hX]
  congr 2
  ring

/-- Graph node RII-D2PHI (RII-MAIN-GAPS §7.2): all seven integrated
source monomials are controlled by the precise two target powers. The
coefficient is fixed by curve and coordinate bounds before X,m,Y. -/
theorem secondScalar_integrated_powers {X m Y q N K L : ℝ}
    (hm : 0 < m) (hmX : m ≤ X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hq : 1 / 2 ≤ q) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hYL : Y ≤ L) (hcurve : Y ^ N * m ^ (-1 : ℝ) ≤ K) :
    X ^ (2 * q + 5 / 2) + Y ^ (4 * N - 2) * m ^ (-(3 / 2) : ℝ) +
      (Y ^ (N - 1) * m ^ (-(1 / 2) : ℝ)) * X ^ (q + 3 / 2) +
      Y ^ (2 * N - 2) * m ^ (-(1 / 2) : ℝ) + Y ^ (N - 1) * X ^ (q + 1) +
      Y ^ (3 * N - 2) * m ^ (-1 : ℝ) + Y ^ (2 * N - 1) * X ^ (q + 1 / 2) ≤
      7 * (1 + K ^ 2 + K + L) *
        (X ^ (2 * q + 5 / 2) + Y ^ (2 * N - 2) * m ^ (-1 : ℝ)) := by
  have hX : 0 < X := hm.trans_le hmX
  have hm1 : m ≤ 1 := hmX.trans hX1
  let T := X ^ (2 * q + 5 / 2) + Y ^ (2 * N - 2) * m ^ (-1 : ℝ)
  let D := 1 + K ^ 2 + K + L
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hD : 1 ≤ D := by dsimp [D]; nlinarith [sq_nonneg K]
  have hDK : K ≤ D := by dsimp [D]; nlinarith [sq_nonneg K]
  have hDK2 : K ^ 2 ≤ D := by dsimp [D]; linarith
  have hDL : L ≤ D := by dsimp [D]; nlinarith [sq_nonneg K]
  have hmain : X ^ (2 * q + 5 / 2) ≤ D * T :=
    (le_add_of_nonneg_right (by positivity)).trans (le_mul_of_one_le_left hT hD)
  have htarget : Y ^ (2 * N - 2) * m ^ (-1 : ℝ) ≤ T :=
    le_add_of_nonneg_left (by positivity)
  have hsing : Y ^ (4 * N - 2) * m ^ (-(3 / 2) : ℝ) ≤ D * T := by
    have hcurve2 : (Y ^ N * m ^ (-1 : ℝ)) ^ 2 ≤ K ^ 2 :=
      (sq_le_sq₀ (by positivity) hK).2 hcurve
    have hmp : m ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hm.le hm1 (by norm_num)
    have he : Y ^ (4 * N - 2) * m ^ (-(3 / 2) : ℝ) =
        (Y ^ (2 * N - 2) * m ^ (-1 : ℝ)) *
          ((Y ^ N * m ^ (-1 : ℝ)) ^ 2 * m ^ (3 / 2 : ℝ)) := by
      rw [mul_pow, pow_two, pow_two]
      calc
        _ = (Y ^ (2 * N - 2) * (Y ^ N * Y ^ N)) *
            (m ^ (-1 : ℝ) * (m ^ (-1 : ℝ) * m ^ (-1 : ℝ)) * m ^ (3 / 2 : ℝ)) := by
              simp only [← Real.rpow_add hY, ← Real.rpow_add hm]
              ring_nf
        _ = _ := by ring
    rw [he]
    have H : (Y ^ N * m ^ (-1 : ℝ)) ^ 2 * m ^ (3 / 2 : ℝ) ≤ K ^ 2 :=
      (mul_le_mul hcurve2 hmp (by positivity) (sq_nonneg K)).trans_eq (mul_one _)
    exact (mul_le_mul_of_nonneg_left H (by positivity)).trans
      ((mul_le_mul htarget hDK2 (sq_nonneg K) hT).trans_eq (mul_comm T D))
  have hmixed := secondScalar_mixed_powers hm hmX hX1 hY (q := q) (N := N)
  have hthird : (Y ^ (N - 1) * m ^ (-(1 / 2) : ℝ)) * X ^ (q + 3 / 2) ≤ D * T :=
    hmixed.1.trans (le_mul_of_one_le_left hT hD)
  have hfourth : Y ^ (2 * N - 2) * m ^ (-(1 / 2) : ℝ) ≤ D * T := by
    have H := Real.rpow_le_rpow_of_exponent_ge hm hm1 (by norm_num : (-1 : ℝ) ≤ -(1 / 2))
    exact ((mul_le_mul_of_nonneg_left H (by positivity)).trans htarget).trans (le_mul_of_one_le_left hT hD)
  have hfifth : Y ^ (N - 1) * X ^ (q + 1) ≤ D * T :=
    hmixed.2.trans (le_mul_of_one_le_left hT hD)
  have hsixth : Y ^ (3 * N - 2) * m ^ (-1 : ℝ) ≤ D * T := by
    have H : Y ^ N ≤ K := by
      have H' : Y ^ N = (Y ^ N * m ^ (-1 : ℝ)) * m := by rw [Real.rpow_neg_one]; field_simp
      rw [H']
      exact (mul_le_mul hcurve hm1 hm.le hK).trans_eq (mul_one _)
    have he : Y ^ (3 * N - 2) * m ^ (-1 : ℝ) =
        Y ^ N * (Y ^ (2 * N - 2) * m ^ (-1 : ℝ)) := by
      rw [← mul_assoc, ← Real.rpow_add hY]
      congr 2
      ring
    rw [he]
    exact (mul_le_mul H htarget (by positivity) hK).trans (mul_le_mul_of_nonneg_right hDK hT)
  have hseventh : Y ^ (2 * N - 1) * X ^ (q + 1 / 2) ≤ D * T := by
    have HX : X ^ (q + 1 / 2) ≤ m ^ (-1 : ℝ) :=
      (Real.rpow_le_one hX.le hX1 (by linarith)).trans
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hm hm1 (by norm_num))
    have he : Y ^ (2 * N - 1) = Y * Y ^ (2 * N - 2) := by
      conv_rhs => lhs; rw [← Real.rpow_one Y]
      rw [← Real.rpow_add hY]
      congr 1
      ring
    rw [he]
    have H := mul_le_mul hYL HX (by positivity) hL
    have H' := mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ Y ^ (2 * N - 2))
    have H'' : Y ^ (2 * N - 2) * (L * m ^ (-1 : ℝ)) ≤ L * T := by
      convert mul_le_mul_of_nonneg_left htarget hL using 1
      ring
    have Hleft : Y * Y ^ (2 * N - 2) * X ^ (q + 1 / 2) ≤
        Y ^ (2 * N - 2) * (L * m ^ (-1 : ℝ)) := by
      convert H' using 1
      ring
    exact Hleft.trans (H''.trans (mul_le_mul_of_nonneg_right hDL hT))
  change _ ≤ 7 * D * T
  linarith only [hmain, hsing, hthird, hfourth, hfifth, hsixth, hseventh]

end CriticalCollapse.RiiOwnerB
