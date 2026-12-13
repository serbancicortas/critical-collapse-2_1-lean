module

public import CriticalCollapse.Proofs.RiiOwnerB.Interpolation

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

/-- Graph node RII-DUPHI (RII-MAIN-GAPS §5.3(c)–(d)): all source exponent
comparisons in the Cauchy–Schwarz and matching-curve errors, uniformly for n≥4.
The sign of c does not occur in these canonical exponents. -/
theorem duPhi_exponent_margins (N δ : ℝ) (hN : 4 ≤ N)
    (hδ : (6 * N - 1) / (4 * N ^ 2) < δ) :
    let q := (2 * N - 1) / (2 * N)
    let α := q * (q + 1)
    let β := (6 * N - 1) / (4 * N ^ 2)
    β = 2 - α ∧
      1 - α < (β + δ) / 2 - 1 ∧
      1 - α < N * β - 3 / 2 ∧
      1 - α < (q - 1) / 2 ∧
      1 - α < q := by
  intro q α β
  have hN0 : 0 < N := by linarith
  have hqlo : 7 / 8 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ (by positivity : 0 < 2 * N)]
    linarith
  have hqhi : q < 1 := by
    dsimp [q]
    rw [div_lt_one (by positivity : 0 < 2 * N)]
    linarith
  have hβhalf := (b8_interpolation_exponents N hN).2.1
  have hident : β = 2 - α := by
    dsimp [β, α, q]
    field_simp
    ring
  have hNβ : 1 / 2 < (N - 1) * β := by
    dsimp [β]
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity : 0 < 4 * N ^ 2)]
    nlinarith [mul_nonneg hN0.le (by linarith : 0 ≤ N - 4)]
  refine ⟨hident, ?_, ?_, ?_, ?_⟩
  · linarith only [hident, hδ]
  · nlinarith only [hident, hNβ]
  · linarith only [hident, hβhalf, hqlo]
  · linarith only [hident, hβhalf, hqlo]

/-- Graph node RII-DUPHI (RII-MAIN-GAPS §5.3(c)–(e)): every displayed
energy and curve-trace error is bounded by the single source asymptotic power
X^(1-alpha) for 0<X≤1. This proves the exponent step without changing any
source hypothesis on the actual scalar field. -/
theorem duPhi_error_powers (N δ X : ℝ) (hN : 4 ≤ N)
    (hδ : (6 * N - 1) / (4 * N ^ 2) < δ) (hX : 0 < X) (hX1 : X ≤ 1) :
    let q := (2 * N - 1) / (2 * N)
    let α := q * (q + 1)
    let β := (6 * N - 1) / (4 * N ^ 2)
    X ^ ((β + δ) / 2 - 1) ≤ X ^ (1 - α) ∧
      X ^ (N * β - 3 / 2) ≤ X ^ (1 - α) ∧
      X ^ ((q - 1) / 2) ≤ X ^ (1 - α) ∧
      X ^ q ≤ X ^ (1 - α) := by
  intro q α β
  obtain ⟨_, h₁, h₂, h₃, h₄⟩ := duPhi_exponent_margins N δ hN hδ
  exact ⟨Real.rpow_le_rpow_of_exponent_ge hX hX1 h₁.le,
    Real.rpow_le_rpow_of_exponent_ge hX hX1 h₂.le,
    Real.rpow_le_rpow_of_exponent_ge hX hX1 h₃.le,
    Real.rpow_le_rpow_of_exponent_ge hX hX1 h₄.le⟩

end CriticalCollapse.RiiOwnerB
