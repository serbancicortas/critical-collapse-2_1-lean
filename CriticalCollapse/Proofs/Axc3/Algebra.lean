module

public import Mathlib

@[expose] public section

/-!
# Partial result for graph node `BNC09-04` (= GT-CT-AXC3b), L211–L236

Only the purely algebraic parts of the node are proved here:

* the three order-3 commuted identities (L218–L220), at the level of jets: the Leibniz expansion
  of `∂_v²`, `∂_u∂_v`, `∂_u²` applied to (wave φ) `2 r M + r_u Q + r_v P = 0`
  (i.e. `2 r M = ã Q − b̃ P` with `ã = −r_u`, `b̃ = r_v`) is rearranged into
  `2 r ψ_uv = (2i+1) ã ψ_v − (2j+1) b̃ ψ_u + L_ij`;
* the loop-block factorisation `(I − 𝒜_L)⁻¹ = (I + 𝒜_L)(I − 𝒜_L²)⁻¹` (L235) in any ring;
* the numerical threshold `θ₀ = 0.027` (node SOURCE_HYPOTHESES) and the two-step bound
  `max(0.367, 0.396) c_θ² ≤ ½` for `0 ≤ θ ≤ θ₀` (L230).

The transport system, the operator-norm bounds on bounded functions and the uniform resolvent
bound are NOT proved here.
-/

namespace CriticalCollapse
namespace Axc3

/-- Graph node BNC09-04 ( L218, source `L₀₂`), jet form: with the jet variables
`P = φ_u`, `Q = φ_v`, `M = φ_uv`, `Q₁ = φ_vv`, `φ_uvv`, `φ_vvv`, `φ_uvvv` and `r, r_u, r_v, r_uv,
r_vv, r_uvv, r_vvv`, if the Leibniz expansion of `∂_v²(2 r M + r_u Q + r_v P)` vanishes, then
`2 r ψ_uv = ã ψ_v − 5 b̃ ψ_u + L₀₂` for `ψ = φ_vv`, `ã = −r_u`, `b̃ = r_v`, with
`L₀₂ = −2 r_uv Q₁ − 4 r_vv M − r_uvv Q − r_vvv P`. -/
theorem bnc0904_commuted02
    (r ru rv ruv rvv ruvv rvvv P Q M Q1 φuvv φvvv φuvvv : ℝ)
    (hW : (2 * rvv * M + 4 * rv * φuvv + 2 * r * φuvvv)
        + (ruvv * Q + 2 * ruv * Q1 + ru * φvvv)
        + (rvvv * P + 2 * rvv * M + rv * φuvv) = 0) :
    2 * r * φuvvv = (2 * 0 + 1) * (-ru) * φvvv - (2 * 2 + 1) * rv * φuvv
      + (-2 * ruv * Q1 - 4 * rvv * M - ruvv * Q - rvvv * P) := by
  linear_combination hW

/-- Graph node BNC09-04 ( L219, source `L₁₁`), jet form: if the Leibniz expansion of
`∂_u∂_v(2 r M + r_u Q + r_v P)` vanishes, then `2 r ψ_uv = 3 ã ψ_v − 3 b̃ ψ_u + L₁₁` for
`ψ = M = φ_uv`, `ã = −r_u`, `b̃ = r_v`, with
`L₁₁ = −4 r_uv M − r_uu Q₁ − r_vv P₁ − r_uuv Q − r_uvv P`. -/
theorem bnc0904_commuted11
    (r ru rv ruu ruv rvv ruuv ruvv P Q M P1 Q1 φuuv φuvv φuuvv : ℝ)
    (hW : (2 * ruv * M + 2 * ru * φuvv + 2 * rv * φuuv + 2 * r * φuuvv)
        + (ruuv * Q + ruu * Q1 + ruv * M + ru * φuvv)
        + (ruvv * P + ruv * M + rvv * P1 + rv * φuuv) = 0) :
    2 * r * φuuvv = (2 * 1 + 1) * (-ru) * φuvv - (2 * 1 + 1) * rv * φuuv
      + (-4 * ruv * M - ruu * Q1 - rvv * P1 - ruuv * Q - ruvv * P) := by
  linear_combination hW

/-- Graph node BNC09-04 ( L220, source `L₂₀`), jet form: if the Leibniz expansion of
`∂_u²(2 r M + r_u Q + r_v P)` vanishes, then `2 r ψ_uv = 5 ã ψ_v − b̃ ψ_u + L₂₀` for
`ψ = P₁ = φ_uu`, `ã = −r_u`, `b̃ = r_v`, with
`L₂₀ = −4 r_uu M − 2 r_uv P₁ − r_uuu Q − r_uuv P`. -/
theorem bnc0904_commuted20
    (r ru rv ruu ruv ruuu ruuv P Q M P1 φuuu φuuv φuuuv : ℝ)
    (hW : (2 * ruu * M + 4 * ru * φuuv + 2 * r * φuuuv)
        + (ruuu * Q + 2 * ruu * M + ru * φuuv)
        + (ruuv * P + 2 * ruv * P1 + rv * φuuu) = 0) :
    2 * r * φuuuv = (2 * 2 + 1) * (-ru) * φuuv - (2 * 0 + 1) * rv * φuuu
      + (-4 * ruu * M - 2 * ruv * P1 - ruuu * Q - ruuv * P) := by
  linear_combination hW

/-- Graph node BNC09-04 ( L235, loop block): in any ring, `(I − A)(I + A) = I − A²`;
if `I − A²` is invertible then so is `I − A`, with inverse `(I + A)(I − A²)⁻¹`. -/
theorem bnc0904_loopFactor {R : Type*} [Ring R] (A : R) (u : Rˣ) (hu : (u : R) = 1 - A ^ 2) :
    (1 - A) * ((1 + A) * ↑u⁻¹) = 1 ∧ ((1 + A) * ↑u⁻¹) * (1 - A) = 1 := by
  have hfac : (1 - A) * (1 + A) = (u : R) := by rw [hu]; noncomm_ring
  have hfac' : (1 + A) * (1 - A) = (u : R) := by rw [hu]; noncomm_ring
  have hc : Commute (u : R) (1 - A) := by
    rw [hu]
    show (1 - A ^ 2) * (1 - A) = (1 - A) * (1 - A ^ 2)
    noncomm_ring
  have hc' : Commute (↑u⁻¹ : R) (1 - A) := hc.units_inv_left
  refine ⟨?_, ?_⟩
  · rw [← mul_assoc, hfac, Units.mul_inv]
  · rw [mul_assoc, hc'.eq, ← mul_assoc, hfac', Units.mul_inv]

/-- Graph node BNC09-04 (SOURCE_HYPOTHESES, threshold): `θ₀ = 0.027` lies in `(0, ½)` and
satisfies `0.40 ((1+θ₀)/(1−θ₀))⁴ ≤ ½`. -/
theorem bnc0904_theta0 :
    (0 : ℝ) < 0.027 ∧ (0.027 : ℝ) < 1 / 2 ∧
      (0.40 : ℝ) * ((1 + 0.027) / (1 - 0.027)) ^ 4 ≤ 1 / 2 := by
  norm_num

/-- Graph node BNC09-04 ( L230, two-step loop bound): for `0 ≤ θ ≤ θ₀ = 0.027` and
`c_θ = ((1+θ)/(1−θ))²`, `max(0.367, 0.396) · c_θ² ≤ ½`; also the one-step norms compose:
`(c_θ/5)(5 c_θ) = c_θ²`. -/
theorem bnc0904_twoStep (θ : ℝ) (h0 : 0 ≤ θ) (hθ : θ ≤ 0.027) :
    max (0.367 : ℝ) 0.396 * (((1 + θ) / (1 - θ)) ^ 2) ^ 2 ≤ 1 / 2 ∧
      (((1 + θ) / (1 - θ)) ^ 2 / 5) * (5 * ((1 + θ) / (1 - θ)) ^ 2) =
        (((1 + θ) / (1 - θ)) ^ 2) ^ 2 := by
  have hpos : (0 : ℝ) < 1 - θ := by linarith
  have hx0 : 0 ≤ (1 + θ) / (1 - θ) := div_nonneg (by linarith) hpos.le
  have hx : (1 + θ) / (1 - θ) ≤ (1 + 0.027) / (1 - 0.027) := by
    rw [div_le_div_iff₀ hpos (by norm_num)]
    nlinarith
  refine ⟨?_, by ring⟩
  have h4 : ((1 + θ) / (1 - θ)) ^ 4 ≤ ((1 + 0.027) / (1 - 0.027)) ^ 4 :=
    pow_le_pow_left₀ hx0 hx 4
  have hm : max (0.367 : ℝ) 0.396 = 0.396 := by norm_num
  rw [hm, ← pow_mul]
  norm_num at h4 ⊢
  nlinarith [h4]

end Axc3
end CriticalCollapse
