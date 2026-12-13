module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

/-- Graph node RII-D2PHI (RII-MAIN-GAPS L.332–333): weighted AM–GM controls
the troublesome B8 monomial uniformly in both variables. This analytic form
separates the exponent inequalities from the source curve-coordinate identity. -/
theorem mixedMonomial_interpolate {X Y q b θ K : ℝ}
    (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y) (hK : 0 ≤ K)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hexp : (2 * q + 1) - (2 * q + 5 / 2) * θ ≤ q)
    {M : ℝ} (hM : M ≤ K * Y ^ (b * θ)) :
    X ^ q * M ≤ K * (X ^ (-(3 / 2) : ℝ) * Y ^ b + X ^ (2 * q + 1)) := by
  let A := X ^ (-(3 / 2) : ℝ) * Y ^ b
  let B := X ^ (2 * q + 1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hYoung := Real.geom_mean_le_arith_mean2_weighted hθ0
    (by linarith : 0 ≤ 1 - θ) hA hB (by ring : θ + (1 - θ) = 1)
  have hpow : X ^ q * Y ^ (b * θ) ≤ A ^ θ * B ^ (1 - θ) := by
    dsimp [A, B]
    rw [Real.mul_rpow (by positivity : 0 ≤ X ^ (-(3 / 2) : ℝ)) (by positivity : 0 ≤ Y ^ b),
      ← Real.rpow_mul hX.le, ← Real.rpow_mul hY.le, ← Real.rpow_mul hX.le]
    rw [mul_right_comm, ← Real.rpow_add hX]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_ge hX hX1
    nlinarith only [hexp]
  calc
    X ^ q * M ≤ X ^ q * (K * Y ^ (b * θ)) :=
      mul_le_mul_of_nonneg_left hM (by positivity)
    _ = K * (X ^ q * Y ^ (b * θ)) := by ring
    _ ≤ K * (A ^ θ * B ^ (1 - θ)) := mul_le_mul_of_nonneg_left hpow hK
    _ ≤ K * (θ * A + (1 - θ) * B) := mul_le_mul_of_nonneg_left hYoung hK
    _ ≤ K * (A + B) := by
      apply mul_le_mul_of_nonneg_left _ hK
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - θ) hA, mul_nonneg hθ0 hB]

/-- Graph node RII-D2PHI (RII-MAIN-GAPS L.333): the canonical interpolation
weight lies in [2/3,1] and meets the required X-exponent inequality for every n≥4.
All exponents are derived from the exact source relation c²=(2n−1)/(2n). -/
theorem b8_interpolation_exponents (N : ℝ) (hN : 4 ≤ N) :
    let q := (2 * N - 1) / (2 * N)
    let β := (6 * N - 1) / (4 * N ^ 2)
    let θ := ((N - 1) * β - 1 / 2) / ((N - 2) * β)
    0 < β ∧ β ≤ 1 / 2 ∧ (2 / 3 : ℝ) ≤ θ ∧ θ ≤ 1 ∧
      (2 * q + 1) - (2 * q + 5 / 2) * θ ≤ q ∧
      (N - 2) * θ = N - 1 - 1 / (2 * β) := by
  intro q β θ
  have hN0 : 0 < N := by linarith
  have hN2 : 0 < N - 2 := by linarith
  have hβ : 0 < β := div_pos (by linarith) (by positivity)
  have hden : 0 < (N - 2) * β := mul_pos hN2 hβ
  have hβhalf : β ≤ 1 / 2 := by
    dsimp [β]
    rw [div_le_iff₀ (by positivity : 0 < 4 * N ^ 2)]
    nlinarith [sq_nonneg (N - 4)]
  have hNβ : 3 / 2 ≤ (N + 1) * β := by
    dsimp [β]
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 4 * N ^ 2)]
    nlinarith
  have hθlo : (2 / 3 : ℝ) ≤ θ := by
    dsimp [θ]
    rw [le_div_iff₀ hden]
    nlinarith only [hNβ]
  have hθhi : θ ≤ 1 := by
    dsimp [θ]
    rw [div_le_iff₀ hden]
    nlinarith only [hβhalf]
  have hq0 : 0 < q := div_pos (by linarith) (by positivity)
  have hq1 : q < 1 := by
    dsimp [q]
    rw [div_lt_one (by positivity : 0 < 2 * N)]
    linarith
  refine ⟨hβ, hβhalf, hθlo, hθhi, ?_, ?_⟩
  · nlinarith [mul_nonneg (by linarith : 0 ≤ θ - 2 / 3)
      (by linarith : 0 ≤ 2 * q + 5 / 2)]
  · dsimp [θ]
    field_simp

/-- Graph node RII-D2PHI (RII-MAIN-GAPS L.332–333): a curve upper bound
Y≤K m^β supplies the inverse-square-root factor needed for interpolation.
The coefficient K^(1/(2β)) is fixed before the point. -/
theorem curve_inverse_sqrt_bound {Y m K β : ℝ}
    (hY : 0 < Y) (hm : 0 < m) (hK : 0 < K) (hβ : 0 < β)
    (hcurve : Y ≤ K * m ^ β) :
    m ^ (-(1 / 2) : ℝ) ≤ K ^ (1 / (2 * β)) * Y ^ (-(1 / (2 * β))) := by
  have hd : 0 < 1 / (2 * β) := by positivity
  have hpow := Real.rpow_le_rpow hY.le hcurve hd.le
  rw [Real.mul_rpow hK.le (by positivity), ← Real.rpow_mul hm.le] at hpow
  have hexp : β * (1 / (2 * β)) = 1 / 2 := by field_simp
  rw [hexp] at hpow
  have hprod : m ^ (-(1 / 2) : ℝ) * Y ^ (1 / (2 * β)) ≤ K ^ (1 / (2 * β)) := by
    have hh := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ m ^ (-(1 / 2) : ℝ))
    calc
      m ^ (-(1 / 2) : ℝ) * Y ^ (1 / (2 * β)) ≤
          m ^ (-(1 / 2) : ℝ) * (K ^ (1 / (2 * β)) * m ^ (1 / 2 : ℝ)) := hh
      _ = K ^ (1 / (2 * β)) := by
        rw [mul_left_comm, ← Real.rpow_add hm]
        norm_num
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hY _)).2 at hprod
  simpa only [Real.rpow_neg hY.le, div_eq_mul_inv] using hprod

/-- Graph node RII-D2PHI (RII-MAIN-GAPS L.333): the full uniform B8
interpolation inequality, with the source canonical exponents and a curve
comparability constant independent of the point. This is the algebraic part
of the node; the I2 integral and continuous-extension clauses remain separate. -/
theorem b8_interpolation (N : ℝ) (hN : 4 ≤ N) {X Y m K : ℝ}
    (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y) (hm : 0 < m) (hK : 0 < K)
    (hcurve : Y ≤ K * m ^ ((6 * N - 1) / (4 * N ^ 2))) :
    let q := (2 * N - 1) / (2 * N)
    let β := (6 * N - 1) / (4 * N ^ 2)
    X ^ q * (Y ^ (N - 1) * m ^ (-(1 / 2) : ℝ)) ≤
      K ^ (1 / (2 * β)) *
        (X ^ (-(3 / 2) : ℝ) * Y ^ (N - 2) + X ^ (2 * q + 1)) := by
  intro q β
  let θ := ((N - 1) * β - 1 / 2) / ((N - 2) * β)
  obtain ⟨hβ, _, hθlo, hθhi, hexp, hident⟩ := b8_interpolation_exponents N hN
  apply mixedMonomial_interpolate hX hX1 hY (by positivity)
    (show 0 ≤ θ by dsimp [θ]; linarith) hθhi hexp
  have hh := mul_le_mul_of_nonneg_left
    (curve_inverse_sqrt_bound hY hm hK hβ hcurve)
    (by positivity : 0 ≤ Y ^ (N - 1))
  calc
    Y ^ (N - 1) * m ^ (-(1 / 2) : ℝ) ≤
        Y ^ (N - 1) * (K ^ (1 / (2 * β)) * Y ^ (-(1 / (2 * β)))) := hh
    _ = K ^ (1 / (2 * β)) * Y ^ ((N - 2) * θ) := by
      rw [mul_left_comm, ← Real.rpow_add hY]
      congr 1
      congr 1
      exact hident.symm

end CriticalCollapse.RiiOwnerB
