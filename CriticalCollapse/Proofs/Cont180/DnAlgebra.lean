module

public import CriticalCollapse.Proofs.Cont180.BondiTransport

@[expose] public section

namespace CriticalCollapse.Cont180

open Set

section DN

variable {k : ℕ} {Λ : ℝ} {S : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}

lemma dn_c2 (hs : IsDoubleNullSolution k Λ S Ω2 r φ) :
    ContDiffOn ℝ 2 φ S ∧ ContDiffOn ℝ 2 r S ∧ ContDiffOn ℝ 2 Ω2 S := by
  have hk : (2 : WithTop ℕ∞) ≤ k := by exact_mod_cast hs.1
  refine ⟨hs.2.2.2.2.1.of_le hk, hs.2.2.2.1.of_le ?_, hs.2.2.1.of_le hk⟩
  have : (k : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_succ k
  exact hk.trans this

lemma dn_dΩ (hs : IsDoubleNullSolution k Λ S Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ S) :
    DifferentiableWithinAt ℝ Ω2 S p :=
  DoubleNull.differentiableWithinAt_of_contDiffOn (dn_c2 hs).2.2 (by norm_num) hp

lemma dn_dr (hs : IsDoubleNullSolution k Λ S Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ S) :
    DifferentiableWithinAt ℝ r S p :=
  DoubleNull.differentiableWithinAt_of_contDiffOn (dn_c2 hs).2.1 (by norm_num) hp

lemma dn_dφ (hs : IsDoubleNullSolution k Λ S Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ S) :
    DifferentiableWithinAt ℝ φ S p :=
  DoubleNull.differentiableWithinAt_of_contDiffOn (dn_c2 hs).1 (by norm_num) hp

lemma dn_dA (hs : IsDoubleNullSolution k Λ S Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ S) :
    DifferentiableWithinAt ℝ (partialV S r) S p :=
  DoubleNull.differentiableWithinAt_partialV (dn_c2 hs).2.1 hs.2.1 hp

lemma dn_dB (hs : IsDoubleNullSolution k Λ S Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ S) :
    DifferentiableWithinAt ℝ (partialU S r) S p :=
  DoubleNull.differentiableWithinAt_partialU (dn_c2 hs).2.1 hs.2.1 hp

lemma dn_dφv (hs : IsDoubleNullSolution k Λ S Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ S) :
    DifferentiableWithinAt ℝ (partialV S φ) S p :=
  DoubleNull.differentiableWithinAt_partialV (dn_c2 hs).1 hs.2.1 hp

lemma dn_dφu (hs : IsDoubleNullSolution k Λ S Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ S) :
    DifferentiableWithinAt ℝ (partialU S φ) S p :=
  DoubleNull.differentiableWithinAt_partialU (dn_c2 hs).1 hs.2.1 hp

/-- Mixed partials of `r` commute. -/
lemma dn_r_comm (hs : IsDoubleNullSolution k Λ S Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ S)
    (hpi : p ∈ closure (interior S)) :
    partialV S (partialU S r) p = Λ * Ω2 p * r p / 2 := by
  have h1 := DoubleNull.partialU_partialV_comm (dn_c2 hs).2.1 hs.2.1 hp hpi
  have h2 := (hs.2.2.2.2.2.2 p hp).2.1
  rw [← h1]
  linarith

/-- Mixed partials of `φ` commute. -/
lemma dn_φ_comm (hs : IsDoubleNullSolution k Λ S Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ S)
    (hpi : p ∈ closure (interior S)) :
    partialV S (partialU S φ) p = partialU S (partialV S φ) p :=
  (DoubleNull.partialU_partialV_comm (dn_c2 hs).1 hs.2.1 hp hpi).symm

/-- (B3) in double-null form: `∂_v(-2 ∂_u r / c) = -Λ Ω² r / c` when `∂_v c = 0`. -/
lemma dn_gammabar_v (hs : IsDoubleNullSolution k Λ S Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ S)
    (hpi : p ∈ closure (interior S)) {c : ℝ × ℝ → ℝ}
    (hc : DifferentiableWithinAt ℝ c S p) (hcv : partialV S c p = 0) (hc0 : c p ≠ 0) :
    partialV S (fun q => -2 * partialU S r q / c q) p = -Λ * Ω2 p * r p / c p := by
  have hU := hs.2.1 p hp
  have e : (fun q => -2 * partialU S r q / c q) = fun q => (-2 * partialU S r q) * (c q)⁻¹ := by
    funext q; rw [div_eq_mul_inv]
  have hdinv : DifferentiableWithinAt ℝ (fun q => (c q)⁻¹) S p := hc.inv hc0
  rw [e, DoubleNull.partialV_mul hU ((dn_dB hs hp).const_mul (-2)) hdinv,
    GT03.partialV_const_mul (-2) hU (dn_dB hs hp)]
  have hinv := partialV_inv' hU hc0 hc
  rw [show partialV S (fun q => (c q)⁻¹) p = -((c p) ^ 2)⁻¹ * partialV S c p from hinv, hcv,
    dn_r_comm hs hp hpi]
  field_simp
  ring

end DN

end CriticalCollapse.Cont180
