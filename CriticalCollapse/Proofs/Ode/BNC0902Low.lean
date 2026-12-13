module

public import Mathlib
public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section

/-!
# Partial result for graph node `BNC09-02` ( L165–L175)

Only the order-1 and order-2 corner relations (J1), (J2) are proved here (by differentiating
(wave φ) at the corner, where `r(c) = 0`). The order-3 relations (J3a), (J3b), (J3) are NOT
proved: they need the limit/difference-quotient argument of the source (the term
`r · ∂⁴φ` is not controlled for a `C³` solution).
-/

namespace CriticalCollapse
namespace Ode

open Set Filter Topology

/-- Partial result for graph node BNC09-02 ( L165–L169), relations (J1), (J2): let
`(Ω², r, φ)` be a `C^k` double-null solution on `D` with `k ≥ 3` (so `φ ∈ C³` up to `c`), and
`c ∈ D` a point of `closure (interior D)` with `r(c) = 0`, `-∂_u r(c) = ∂_v r(c) = A ≠ 0`.
With `p_ij = ∂_u^i ∂_v^j φ(c)` and `r_ij = ∂_u^i ∂_v^j r(c)`:
(J1) `p₁₀ = p₀₁`; (J2) `3A p₁₁ = A p₂₀ + r₂₀ p₁₀` and `A p₀₂ = A p₂₀ + (r₂₀ + r₀₂) p₁₀`. -/
theorem bnc0902_J1_J2 {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hk : 3 ≤ k) {c : ℝ × ℝ} (hc : c ∈ D)
    (hci : c ∈ closure (interior D)) {A : ℝ} (hA : A ≠ 0) (hr0 : r c = 0)
    (hru : -partialU D r c = A) (hrv : partialV D r c = A) :
    partialU D φ c = partialV D φ c ∧
    3 * A * partialU D (partialV D φ) c =
      A * partialU D (partialU D φ) c + partialU D (partialU D r) c * partialU D φ c ∧
    A * partialV D (partialV D φ) c =
      A * partialU D (partialU D φ) c +
        (partialU D (partialU D r) c + partialV D (partialV D r) c) * partialU D φ c := by
  obtain ⟨-, hD, -, hr, hφ, -, heq⟩ := hsol
  have hud : UniqueDiffWithinAt ℝ D c := hD c hc
  have hφ3 : ContDiffOn ℝ 3 φ D := hφ.of_le (by exact_mod_cast hk)
  have hφ2 : ContDiffOn ℝ 2 φ D := hφ3.of_le (by norm_num)
  have hr3 : ContDiffOn ℝ 3 r D := hr.of_le (by exact_mod_cast (by omega : 3 ≤ k + 1))
  have hr2 : ContDiffOn ℝ 2 r D := hr3.of_le (by norm_num)
  have hwave := (heq c hc).1
  have hwr := (heq c hc).2.1
  -- (J1)
  have hu0 : partialU D r c = -A := by linarith
  have hJ1 : partialU D φ c = partialV D φ c := by
    rw [hr0, hu0, hrv] at hwave
    have : A * (partialU D φ c - partialV D φ c) = 0 := by linear_combination hwave
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hA
    · linarith
  -- regularity of the ingredients
  have hNc : ContDiffOn ℝ 1 (partialU D (partialV D φ)) D :=
    DoubleNull.contDiffOn_partialU (n := 1)
      (DoubleNull.contDiffOn_partialV (n := 2) (hφ3.of_le (by norm_num)) hD) hD
  have dN : DifferentiableWithinAt ℝ (partialU D (partialV D φ)) D c :=
    DoubleNull.differentiableWithinAt_of_contDiffOn hNc (by norm_num) hc
  have dr : DifferentiableWithinAt ℝ r D c :=
    DoubleNull.differentiableWithinAt_of_contDiffOn hr3 (by norm_num) hc
  have dur : DifferentiableWithinAt ℝ (partialU D r) D c :=
    DoubleNull.differentiableWithinAt_partialU hr2 hD hc
  have dvr : DifferentiableWithinAt ℝ (partialV D r) D c :=
    DoubleNull.differentiableWithinAt_partialV hr2 hD hc
  have dP : DifferentiableWithinAt ℝ (partialU D φ) D c :=
    DoubleNull.differentiableWithinAt_partialU hφ2 hD hc
  have dQ : DifferentiableWithinAt ℝ (partialV D φ) D c :=
    DoubleNull.differentiableWithinAt_partialV hφ2 hD hc
  have d2r : DifferentiableWithinAt ℝ (fun q => 2 * r q) D c := dr.const_mul 2
  -- the identity 2 r N = -(r_u Q) - r_v P holds on all of D
  have hEq : EqOn (fun q => (2 * r q) * partialU D (partialV D φ) q)
      (fun q => -(partialU D r q * partialV D φ q) - partialV D r q * partialU D φ q) D :=
    fun q hq => (heq q hq).1
  have hLu := DoubleNull.partialU_congr hEq hc
  have hLv := DoubleNull.partialV_congr hEq hc
  rw [DoubleNull.partialU_mul hud d2r dN,
    DoubleNull.partialU_sub (f := fun q => -(partialU D r q * partialV D φ q))
      (g := fun q => partialV D r q * partialU D φ q) hud (dur.mul dQ).neg (dvr.mul dP)] at hLu
  rw [DoubleNull.partialV_mul hud d2r dN,
    DoubleNull.partialV_sub (f := fun q => -(partialU D r q * partialV D φ q))
      (g := fun q => partialV D r q * partialU D φ q) hud (dur.mul dQ).neg (dvr.mul dP)] at hLv
  have negU : ∀ f : ℝ × ℝ → ℝ, partialU D (fun q => -f q) c = -partialU D f c := fun f => by
    simp only [partialU, fderivWithin_fun_neg hud, neg_apply]
  have negV : ∀ f : ℝ × ℝ → ℝ, partialV D (fun q => -f q) c = -partialV D f c := fun f => by
    simp only [partialV, fderivWithin_fun_neg hud, neg_apply]
  have c2U : partialU D (fun q => 2 * r q) c = 2 * partialU D r c := by
    simp only [partialU, fderivWithin_const_mul hud dr, smul_apply,
      smul_eq_mul]
  have c2V : partialV D (fun q => 2 * r q) c = 2 * partialV D r c := by
    simp only [partialV, fderivWithin_const_mul hud dr, smul_apply,
      smul_eq_mul]
  rw [negU, DoubleNull.partialU_mul hud dur dQ, DoubleNull.partialU_mul hud dvr dP, c2U] at hLu
  rw [negV, DoubleNull.partialV_mul hud dur dQ, DoubleNull.partialV_mul hud dvr dP, c2V] at hLv
  -- Schwarz at c
  have hsφ : partialV D (partialU D φ) c = partialU D (partialV D φ) c :=
    (DoubleNull.partialU_partialV_comm hφ2 hD hc hci).symm
  have hsr : partialV D (partialU D r) c = partialU D (partialV D r) c :=
    (DoubleNull.partialU_partialV_comm hr2 hD hc hci).symm
  have hr11 : partialU D (partialV D r) c = 0 := by
    rw [hr0] at hwr; linarith
  rw [hr0] at hLu hLv
  rw [hsφ, hsr, hr11] at hLv
  rw [hr11] at hLu
  have hu : partialU D r c = -A := by linarith
  rw [hu, hrv] at hLu hLv
  refine ⟨hJ1, ?_, ?_⟩
  · rw [hJ1]; linear_combination -hLu
  · have h2 : 3 * A * partialU D (partialV D φ) c =
        A * partialU D (partialU D φ) c + partialU D (partialU D r) c * partialU D φ c := by
      rw [hJ1]; linear_combination -hLu
    rw [hJ1] at h2 hLv ⊢
    linarith
end Ode
end CriticalCollapse
