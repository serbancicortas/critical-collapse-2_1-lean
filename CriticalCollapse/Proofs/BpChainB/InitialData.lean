module

public import CriticalCollapse.Proofs.BpChainB.Constants
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace CriticalCollapse.BpChainB

/-- BP-PERT#initial-data,: the exact square integral
of the source cone shift λv^p. This is the integral clause, not the whole node. -/
theorem bpPert_initialData_square (p : ℕ) (lam v : ℝ) :
    (∫ t in (0 : ℝ)..v, (lam * t ^ p) ^ 2) = lam ^ 2 * v ^ (2 * p + 1) / (2 * p + 1) := by
  have he : (fun t : ℝ => (lam * t ^ p) ^ 2) = (fun t => lam ^ 2 * t ^ (2 * p)) := by
    funext t
    rw [mul_pow, ← pow_mul, Nat.mul_comm p 2]
  rw [he, intervalIntegral.integral_const_mul, integral_pow]
  simp only [zero_pow (by omega : 2 * p + 1 ≠ 0), sub_zero]
  push_cast
  ring

/-- BP-PERT#initial-data, L.659: the exact energy integral for any cone
traces with the shift stated in the node's hypotheses. -/
theorem bpPert_initialData_square_of_shift (p : ℕ) (lam : ℝ) {v : ℝ}
    (hv : 0 ≤ v) (theta0 thetal : ℝ → ℝ)
    (hshift : ∀ t ∈ Set.Icc 0 v, thetal t = theta0 t + lam * t ^ p) :
    (∫ t in (0 : ℝ)..v, (thetal t - theta0 t) ^ 2) =
      lam ^ 2 * v ^ (2 * p + 1) / (2 * p + 1) := by
  calc
    _ = ∫ t in (0 : ℝ)..v, (lam * t ^ p) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hv] at ht
      dsimp only
      rw [hshift t ht]
      congr 1
      ring
    _ = _ := bpPert_initialData_square p lam v

/-- BP-PERT#initial-data, L.663-664: S1 absorbs the two source contributions
to the outgoing lapse ratio. The actual lapse-ratio identity remains to prove. -/
theorem bpPert_initialData_S1 {L U gamma v a : ℝ} (hv : 0 < v)
    (hU : 0 ≤ U) (hgamma : 0 ≤ gamma)
    (hS1 : 40000 * L * v ^ (3 / 4 : ℝ) + v ^ (1 / 4 : ℝ) * a ≤ 1) :
    40000 * L * gamma * v * U + gamma * v ^ (1 / 2 : ℝ) * U * a ≤
      v ^ (1 / 4 : ℝ) * U * gamma := by
  have hmul := mul_le_mul_of_nonneg_right hS1
    (show 0 ≤ v ^ (1 / 4 : ℝ) * U * gamma by positivity)
  have h34 : v ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) = v := by
    rw [← Real.rpow_add hv]
    norm_num
  have h14 : v ^ (1 / 4 : ℝ) * v ^ (1 / 4 : ℝ) = v ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hv]
    norm_num
  calc
    _ = (40000 * L * (v ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ)) +
        (v ^ (1 / 4 : ℝ) * v ^ (1 / 4 : ℝ)) * a) * U * gamma := by rw [h34, h14]; ring
    _ = (40000 * L * v ^ (3 / 4 : ℝ) + v ^ (1 / 4 : ℝ) * a) *
        (v ^ (1 / 4 : ℝ) * U * gamma) := by ring
    _ ≤ _ := by simpa only [one_mul] using hmul

end CriticalCollapse.BpChainB
