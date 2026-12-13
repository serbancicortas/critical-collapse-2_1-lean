module

public import CriticalCollapse.Proofs.Gt18p.WeightedSchwarz

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set

/-- BP-PERT-a#edge-identities, (K4),:
the L¹ difference bound follows directly from source H2 by Cauchy-Schwarz.
This is the K4 subclause; the geometric K1-K3 and E0 clauses remain separate. -/
theorem bpPertA_edge_K4 (p : ℕ) {lam b v : ℝ} (hv : 0 ≤ v)
    {thetaDiff : ℝ → ℝ} (htheta : ContinuousOn thetaDiff (Icc 0 v))
    (hH2 : (∫ t in (0 : ℝ)..v, thetaDiff t ^ 2) ≤
      100 * lam ^ 2 * v ^ (2 * p + 1) * Real.exp (2 * b)) :
    (∫ t in (0 : ℝ)..v, |thetaDiff t|) ≤
      10 * |lam| * v ^ (p + 1) * Real.exp b := by
  have hcs := Gt18p.interval_weighted_integral_sq_le (r := fun _ => (1 : ℝ)) hv
    continuousOn_const htheta.abs (by intro _ _; norm_num)
  simp only [inv_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_one, one_mul, sq_abs] at hcs
  have hbound := hcs.trans (mul_le_mul_of_nonneg_left hH2 hv)
  have he : Real.exp (2 * b) = (Real.exp b) ^ 2 := by
    rw [show 2 * b = b + b by ring, Real.exp_add, pow_two]
  have hpow : v * v ^ (2 * p + 1) = (v ^ (p + 1)) ^ 2 := by
    rw [← pow_succ', ← pow_mul]
    congr 1
    omega
  have hsq : v * (100 * lam ^ 2 * v ^ (2 * p + 1) * Real.exp (2 * b)) =
      (10 * |lam| * v ^ (p + 1) * Real.exp b) ^ 2 := by
    rw [he]
    calc
      _ = 100 * lam ^ 2 * (v * v ^ (2 * p + 1)) * (Real.exp b) ^ 2 := by ring
      _ = _ := by rw [hpow, mul_pow, mul_pow, mul_pow, sq_abs]; ring
  rw [hsq] at hbound
  have hrhs : 0 ≤ 10 * |lam| * v ^ (p + 1) * Real.exp b := by positivity
  exact (sq_le_sq₀ (by
    apply intervalIntegral.integral_nonneg hv
    intro _ _
    exact abs_nonneg _) hrhs).mp hbound

end CriticalCollapse.BpChainB
