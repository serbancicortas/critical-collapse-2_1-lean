module

public import CriticalCollapse.Proofs.Cont180.DnAlgebra3

@[expose] public section

namespace CriticalCollapse.Cont180

open Set

section DN4

variable {k : ℕ} {Λ : ℝ} {S : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}

lemma dn_E1 (hs : IsDoubleNullSolution k Λ S Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ S)
    (hρ : r p ≠ 0) :
    partialU S (partialV S φ) p =
      (-(partialU S r p * partialV S φ p) - partialV S r p * partialU S φ p) / (2 * r p) := by
  have E1 := (hs.2.2.2.2.2.2 p hp).1
  field_simp
  linarith

lemma dn_Au (hs : IsDoubleNullSolution k Λ S Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ S) :
    partialU S (partialV S r) p = Λ * Ω2 p * r p / 2 := by
  have E2 := (hs.2.2.2.2.2.2 p hp).2.1
  linarith

/-- Differentiability of `∂_v φ / ∂_v r` within `S`. -/
lemma dn_dX0 (hs : IsDoubleNullSolution k Λ S Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ S)
    (hA : partialV S r p ≠ 0) :
    DifferentiableWithinAt ℝ (fun q => partialV S φ q / partialV S r q) S p :=
  dwa_div (dn_dφv hs hp) (dn_dA hs hp) hA

/-- (B1) in double-null form. -/
lemma dn_B1 (hs : IsDoubleNullSolution k Λ S Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ S)
    (hpi : p ∈ closure (interior S)) {c : ℝ × ℝ → ℝ}
    (hc : DifferentiableWithinAt ℝ c S p) (hcv : partialV S c p = 0) (hc0 : c p ≠ 0)
    (hA : partialV S r p ≠ 0) (hρ : r p ≠ 0) :
    2 * ((partialU S (fun q => partialV S φ q / partialV S r q) p -
        partialU S r p / partialV S r p *
          partialV S (fun q => partialV S φ q / partialV S r q) p) / c p) +
      (r p)⁻¹ * ((partialU S φ p - partialU S r p / partialV S r p * partialV S φ p) / c p) -
      (r p)⁻¹ * (partialV S (fun q => r q * (-2 * partialU S r q / c q) *
        (partialV S φ q / partialV S r q)) p / partialV S r p) = 0 := by
  have hU := hs.2.1 p hp
  have dr := dn_dr hs hp
  have dB := dn_dB hs hp
  have dgb : DifferentiableWithinAt ℝ (fun q => -2 * partialU S r q / c q) S p :=
    dwa_div (dB.const_mul (-2)) hc hc0
  have d1 : DifferentiableWithinAt ℝ (fun q => r q * (-2 * partialU S r q / c q)) S p :=
    dr.mul dgb
  have dX := dn_dX0 hs hp hA
  rw [DoubleNull.partialV_mul hU d1 dX, DoubleNull.partialV_mul hU dr dgb,
    dn_gammabar_v hs hp hpi hc hcv hc0,
    partialV_div' hU hA (dn_dφv hs hp) (dn_dA hs hp),
    partialU_div' hU hA (dn_dφv hs hp) (dn_dA hs hp), dn_Au hs hp, dn_E1 hs hp hρ]
  have hΩ := (hs.2.2.2.2.2.1 p hp).ne'
  field_simp
  ring

/-- (B1-out) in double-null form. -/
lemma dn_B1out (hs : IsDoubleNullSolution k Λ S Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ S)
    (hpi : p ∈ closure (interior S)) {c : ℝ × ℝ → ℝ}
    (hc : DifferentiableWithinAt ℝ c S p) (hcv : partialV S c p = 0) (hc0 : c p ≠ 0)
    (hA : partialV S r p ≠ 0) (hρ : r p ≠ 0) :
    2 * r p * (partialV S (fun q => partialU S φ q / c q) p / partialV S r p) +
        partialU S φ p / c p =
      (-2 * partialU S r p / c p) / 2 * (partialV S φ p / partialV S r p) := by
  have hU := hs.2.1 p hp
  rw [partialV_div' hU hc0 (dn_dφu hs hp) hc, hcv, dn_φ_comm hs hp hpi, dn_E1 hs hp hρ]
  field_simp
  ring

/-- (B1-in) in double-null form: `nX = ∂_ρ Y + ½ ∂_ρ γ̄ X`. -/
lemma dn_B1in (hs : IsDoubleNullSolution k Λ S Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ S)
    (hpi : p ∈ closure (interior S)) {c : ℝ × ℝ → ℝ}
    (hc : DifferentiableWithinAt ℝ c S p) (hcv : partialV S c p = 0) (hc0 : c p ≠ 0)
    (hA : partialV S r p ≠ 0) (hρ : r p ≠ 0) :
    (partialU S (fun q => partialV S φ q / partialV S r q) p -
        partialU S r p / partialV S r p *
          partialV S (fun q => partialV S φ q / partialV S r q) p) / c p -
      (-2 * partialU S r p / c p) / 2 *
        (partialV S (fun q => partialV S φ q / partialV S r q) p / partialV S r p) =
      partialV S (fun q => partialU S φ q / c q) p / partialV S r p +
        1 / 2 * (partialV S (fun q => -2 * partialU S r q / c q) p / partialV S r p) *
          (partialV S φ p / partialV S r p) ∧
    partialV S (fun q => partialU S φ q / c q) p / partialV S r p =
      ((-2 * partialU S r p / c p) * (partialV S φ p / partialV S r p) -
        2 * (partialU S φ p / c p)) / (4 * r p) := by
  have hU := hs.2.1 p hp
  have hΩ := (hs.2.2.2.2.2.1 p hp).ne'
  constructor
  · rw [dn_gammabar_v hs hp hpi hc hcv hc0, partialV_div' hU hc0 (dn_dφu hs hp) hc, hcv,
      dn_φ_comm hs hp hpi, partialV_div' hU hA (dn_dφv hs hp) (dn_dA hs hp),
      partialU_div' hU hA (dn_dφv hs hp) (dn_dA hs hp), dn_Au hs hp]
    field_simp
    ring
  · rw [partialV_div' hU hc0 (dn_dφu hs hp) hc, hcv, dn_φ_comm hs hp hpi, dn_E1 hs hp hρ]
    field_simp
    ring

/-- (B1-ξ) in double-null form: `∂_v(r ξ) = - r ∂_v w` for `ξ = w - γ̄ X`. -/
lemma dn_Bxi (hs : IsDoubleNullSolution k Λ S Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ S)
    (hpi : p ∈ closure (interior S)) {c : ℝ × ℝ → ℝ}
    (hc : DifferentiableWithinAt ℝ c S p) (hcv : partialV S c p = 0) (hc0 : c p ≠ 0)
    (hA : partialV S r p ≠ 0) (hρ : r p ≠ 0) :
    partialV S (fun q => r q * ((partialU S φ q - partialU S r q / partialV S r q *
        partialV S φ q) / c q - (-2 * partialU S r q / c q) *
          (partialV S φ q / partialV S r q))) p =
      - r p * partialV S (fun q => (partialU S φ q - partialU S r q / partialV S r q *
        partialV S φ q) / c q) p := by
  have hU := hs.2.1 p hp
  have dr := dn_dr hs hp
  have dB := dn_dB hs hp
  have dA := dn_dA hs hp
  have dBA : DifferentiableWithinAt ℝ (fun q => partialU S r q / partialV S r q) S p :=
    dwa_div dB dA hA
  have dprod : DifferentiableWithinAt ℝ (fun q => partialU S r q / partialV S r q *
      partialV S φ q) S p := dBA.mul (dn_dφv hs hp)
  have dnum : DifferentiableWithinAt ℝ (fun q => partialU S φ q -
      partialU S r q / partialV S r q * partialV S φ q) S p :=
    (dn_dφu hs hp).sub dprod
  have dw : DifferentiableWithinAt ℝ (fun q => (partialU S φ q -
      partialU S r q / partialV S r q * partialV S φ q) / c q) S p := dwa_div dnum hc hc0
  have dgb : DifferentiableWithinAt ℝ (fun q => -2 * partialU S r q / c q) S p :=
    dwa_div (dB.const_mul (-2)) hc hc0
  have dX := dn_dX0 hs hp hA
  have dgX : DifferentiableWithinAt ℝ (fun q => (-2 * partialU S r q / c q) *
      (partialV S φ q / partialV S r q)) S p := dgb.mul dX
  have dsub : DifferentiableWithinAt ℝ (fun q => (partialU S φ q - partialU S r q /
      partialV S r q * partialV S φ q) / c q - (-2 * partialU S r q / c q) *
        (partialV S φ q / partialV S r q)) S p := dw.sub dgX
  rw [DoubleNull.partialV_mul hU dr dsub, DoubleNull.partialV_sub hU dw dgX,
    DoubleNull.partialV_mul hU dgb dX, dn_gammabar_v hs hp hpi hc hcv hc0,
    partialV_div' hU hc0 dnum hc, hcv,
    DoubleNull.partialV_sub hU (dn_dφu hs hp) dprod,
    DoubleNull.partialV_mul hU dBA (dn_dφv hs hp), partialV_div' hU hA dB dA,
    partialV_div' hU hA (dn_dφv hs hp) dA, dn_φ_comm hs hp hpi, dn_E1 hs hp hρ,
    dn_r_comm hs hp hpi]
  have hΩ := (hs.2.2.2.2.2.1 p hp).ne'
  field_simp
  ring

end DN4

end CriticalCollapse.Cont180
