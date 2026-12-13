module

public import CriticalCollapse.Proofs.MiscBGB.Families

@[expose] public section

namespace CriticalCollapse.MiscBGB

/-- IIF-BG case-I scalar conversion (II-F-CLOSE section 2.1(S6)):
the raw |uv|^(-1/2) estimate and the actual dv/dV monomial give exactly
the source Phi_1 weight; no extra V loss is introduced. -/
theorem caseI_scalar_weight {n : ℕ} (hn : 1 ≤ n) {U W : ℝ}
    (hU : 0 < U) (hW : 0 < W) :
    W ^ (2 * n - 1) * (U * W ^ (2 * n)) ^ (-1 / 2 : ℝ) =
      W ^ (n - 1) * U ^ (-1 / 2 : ℝ) := by
  rw [Real.mul_rpow hU.le (pow_nonneg hW.le _),
    ← Real.rpow_natCast W (2 * n), ← Real.rpow_mul hW.le,
    ← Real.rpow_natCast W (2 * n - 1), ← Real.rpow_natCast W (n - 1)]
  have hexp : ((2 * n - 1 : ℕ) : ℝ) + ((2 * n : ℕ) : ℝ) * (-1 / 2 : ℝ) =
      ((n - 1 : ℕ) : ℝ) := by
    norm_num [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_sub hn]
    ring
  calc
    _ = (W ^ ((2 * n - 1 : ℕ) : ℝ) * W ^ (((2 * n : ℕ) : ℝ) * (-1 / 2 : ℝ))) *
        U ^ (-1 / 2 : ℝ) := by ring
    _ = W ^ (((2 * n - 1 : ℕ) : ℝ) + ((2 * n : ℕ) : ℝ) * (-1 / 2 : ℝ)) *
        U ^ (-1 / 2 : ℝ) := by rw [Real.rpow_add hW]
    _ = _ := by rw [hexp]

/-- IIF-BG case-I S6 (II-F-CLOSE section 2.1): the landed raw Region I
scalar majorant transforms to the stronger single-Phi_1 outgoing bound,
with coefficient 2nC independent of epsilon and the initial cone. -/
theorem iifBg_caseI_scalar {n : ℕ} (hn : 4 ≤ n) {U V C X : ℝ}
    (hU : 0 < U) (hV : V < 0)
    (hRaw : |X| ≤ C * (U * |V| ^ (2 * n)) ^ (-1 / 2 : ℝ)) :
    |(2 * (n : ℝ) * |V| ^ (2 * n - 1)) * X| ≤
      (2 * (n : ℝ) * C) * (|V| ^ (n - 1) * U ^ (-1 / 2 : ℝ)) := by
  have hW : 0 < |V| := abs_pos.mpr hV.ne
  have hJ : 0 ≤ 2 * (n : ℝ) * |V| ^ (2 * n - 1) := by positivity
  rw [abs_mul, abs_of_nonneg hJ]
  calc
    _ ≤ (2 * (n : ℝ) * |V| ^ (2 * n - 1)) *
        (C * (U * |V| ^ (2 * n)) ^ (-1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hRaw hJ
    _ = (2 * (n : ℝ) * C) *
        (|V| ^ (2 * n - 1) * (U * |V| ^ (2 * n)) ^ (-1 / 2 : ℝ)) := by ring
    _ = _ := by rw [caseI_scalar_weight (by omega : 1 ≤ n) hU hW]

/-- IIF-BG case-I S2 (II-F-CLOSE section 2.1): the precise raw lapse
weight cancels the outgoing Jacobian when c^2=1-1/(2n). -/
theorem caseI_lapse_weight {n : ℕ} (hn : 1 ≤ n) {U W a : ℝ}
    (ha : a = 1 - 1 / (2 * (n : ℝ))) (hU : 0 < U) (hW : 0 < W) :
    W ^ (2 * n - 1) * (U / W ^ (2 * n)) ^ a = U ^ a := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hExp : (2 * (n : ℝ)) * a = (2 * n - 1 : ℕ) := by
    rw [ha]
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    field_simp
  rw [Real.div_rpow hU.le (pow_nonneg hW.le _),
    ← Real.rpow_natCast W (2 * n), ← Real.rpow_mul hW.le]
  norm_num only [Nat.cast_mul, Nat.cast_ofNat] at hExp ⊢
  rw [hExp, Real.rpow_natCast]
  field_simp

/-- IIF-BG case-I S2: the raw Region I lapse comparison supplies the
source outgoing lapse upper bound with coefficient 2nC. -/
theorem iifBg_caseI_lapse {n : ℕ} (hn : 4 ≤ n) {U V a C O : ℝ}
    (ha : a = 1 - 1 / (2 * (n : ℝ))) (hU : 0 < U) (hV : V < 0)
    (hRaw : O ≤ C * (U / |V| ^ (2 * n)) ^ a) :
    (2 * (n : ℝ) * |V| ^ (2 * n - 1)) * O ≤ (2 * (n : ℝ) * C) * U ^ a := by
  have hW : 0 < |V| := abs_pos.mpr hV.ne
  calc
    _ ≤ (2 * (n : ℝ) * |V| ^ (2 * n - 1)) *
        (C * (U / |V| ^ (2 * n)) ^ a) := by gcongr
    _ = (2 * (n : ℝ) * C) * (|V| ^ (2 * n - 1) * (U / |V| ^ (2 * n)) ^ a) := by ring
    _ = _ := by rw [caseI_lapse_weight (by omega : 1 ≤ n) ha hU hW]

end CriticalCollapse.MiscBGB
