module

public import CriticalCollapse.Proofs.BdBondi.Identities
public import Mathlib.Tactic

@[expose] public section

namespace CriticalCollapse.MiscBGB

open Set Gt36

/-- IIF-R proof intermediate (equation 3.4.1):
the exact two-chart factorization has the own-chart log-ratio and no
coordinate Jacobian. This is an algebraic helper, not the IIF-R estimates. -/
theorem iifR_factorization {g ge r re v ve : ℝ}
    (hg : g ≠ 0) (hr : r ≠ 0) (hv : 0 < v) (hve : 0 < ve) :
    ge * re * ve - g * r * v =
      g * r * v * ((1 + (ge / g - 1)) * (1 + (re - r) / r) *
        Real.exp (Real.log ve - Real.log v) - 1) := by
  rw [Real.exp_sub, Real.exp_log hve, Real.exp_log hv]
  field_simp
  <;> ring

/-- IIF-R proof intermediate: the frozen
radius wave equations imply the exact own-chart mixed derivative
difference identity. The two points represent the same physical point
in their respective charts when this helper is used on the first strip. -/
theorem iifR_waveIdentity {Λ : ℝ} {D De : Set (ℝ × ℝ)}
    {O r φ Oe re φe : ℝ × ℝ → ℝ} {p pe : ℝ × ℝ}
    (hs : IsDoubleNullSolution 2 Λ D O r φ)
    (hse : IsDoubleNullSolution 2 Λ De Oe re φe)
    (hp : p ∈ D) (hpe : pe ∈ De)
    (hi : p ∈ closure (interior D)) (hie : pe ∈ closure (interior De))
    (hr : r p ≠ 0) (hv : 0 < partialV D r p) (hve : 0 < partialV De re pe) :
    partialV De (partialU De re) pe - partialV D (partialU D r) p =
      (Λ / 2) * bondiGamma D O r p * r p * partialV D r p *
        ((1 + (bondiGamma De Oe re pe / bondiGamma D O r p - 1)) *
          (1 + (re pe - r p) / r p) *
          Real.exp (Real.log (partialV De re pe) - Real.log (partialV D r p)) - 1) := by
  have hwr := (hs.2.2.2.2.2.2 p hp).2.1
  have hwre := (hse.2.2.2.2.2.2 pe hpe).2.1
  rw [DoubleNull.partialU_partialV_comm
    (hs.2.2.2.1.of_le (by norm_num)) hs.2.1 hp hi] at hwr
  rw [DoubleNull.partialU_partialV_comm
    (hse.2.2.2.1.of_le (by norm_num)) hse.2.1 hpe hie] at hwre
  have hg : bondiGamma D O r p ≠ 0 :=
    div_ne_zero (hs.2.2.2.2.2.1 p hp).ne' hv.ne'
  have hid := iifR_factorization hg hr hv hve
    (ge := bondiGamma De Oe re pe) (re := re pe)
  have hb : bondiGamma D O r p * partialV D r p = O p := by
    exact div_mul_cancel₀ _ hv.ne'
  have he : bondiGamma De Oe re pe * partialV De re pe = Oe pe := by
    exact div_mul_cancel₀ _ hve.ne'
  have heq := congrArg (fun x : ℝ => (Λ / 2) * x) hid
  calc
    _ = (Λ / 2) * (Oe pe * re pe - O p * r p) := by nlinarith [hwr, hwre]
    _ = (Λ / 2) * (bondiGamma De Oe re pe * re pe * partialV De re pe -
        bondiGamma D O r p * r p * partialV D r p) := by
      rw [mul_right_comm _ (re pe), he, mul_right_comm _ (r p), hb]
    _ = _ := by simpa only [mul_assoc] using heq

/-- IIF-GAM proof intermediate (equation 5.1):
the exact expansion of the chart-covariant gamma equation, including
both scalar cross terms and the square of the scalar difference. -/
theorem iifGam_factorization {g ge r re v ve φv φve ε : ℝ}
    (hg : g ≠ 0) (hr : r ≠ 0) (hv : 0 < v) (hve : 0 < ve) :
    ge * re / ve * φve ^ 2 - g * r / v * φv ^ 2 =
      let P := φve - (1 - ε) * φv
      let κ := (1 + (ge / g - 1)) * (1 + (re - r) / r) *
        Real.exp (-(Real.log ve - Real.log v)) - 1
      let W := g * r / v
      W * (((1 + κ) * (1 - ε) ^ 2 - 1) * φv ^ 2 +
        (1 + κ) * (2 * (1 - ε) * P * φv + P ^ 2)) := by
  dsimp only
  rw [neg_sub, Real.exp_sub, Real.exp_log hv, Real.exp_log hve]
  field_simp
  <;> ring

/-- IIF-PHI proof intermediate (TP):
subtracting the two scalar wave equations gives the stated source,
with each outgoing derivative taken in its own chart. -/
theorem iifPhi_transportP {Λ ε : ℝ} {D De : Set (ℝ × ℝ)}
    {O r φ Oe re φe : ℝ × ℝ → ℝ} {p pe : ℝ × ℝ}
    (hs : IsDoubleNullSolution 2 Λ D O r φ)
    (hse : IsDoubleNullSolution 2 Λ De Oe re φe)
    (hp : p ∈ D) (hpe : pe ∈ De) (hr : r p ≠ 0) (hre : re pe ≠ 0) :
    let P := partialV De φe pe - (1 - ε) * partialV D φ p
    let Q := partialU De φe pe - (1 - ε) * partialU D φ p
    2 * (partialU De (partialV De φe) pe -
      (1 - ε) * partialU D (partialV D φ) p) + partialU De re pe / re pe * P =
      -(partialV De re pe / re pe) * Q - (1 - ε) *
        ((partialU De re pe / re pe - partialU D r p / r p) * partialV D φ p +
          (partialV De re pe / re pe - partialV D r p / r p) * partialU D φ p) := by
  have hw := (hs.2.2.2.2.2.2 p hp).1
  have hwe := (hse.2.2.2.2.2.2 pe hpe).1
  dsimp only
  field_simp [hr, hre]
  linear_combination r p * hwe - (1 - ε) * re pe * hw

end CriticalCollapse.MiscBGB
