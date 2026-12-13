module

public import CriticalCollapse.Proofs.BpChainB.TermIAnalysis

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory

/-- BP-PERT-b#terms,: integrate the
real power in Piece B with its exact source denominator, including v=0. -/
theorem termIIB_integral_power {p : ℕ} (hp : 2 ≤ p) {v : ℝ} (hv : 0 ≤ v) :
    (∫ t in (0 : ℝ)..v, t^(2*p+7/2 : ℝ)) ≤ v^(2*p+9/2 : ℝ)/(17/2 : ℝ) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  rw [integral_rpow (Or.inl (by linarith only [hpR] : (-1 : ℝ) < 2*p+7/2))]
  rw [Real.zero_rpow (by positivity : (2*p+7/2 : ℝ)+1 ≠ 0),sub_zero]
  have he : (2*p+7/2 : ℝ)+1 = 2*p+9/2 := by ring
  rw [he]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hv _) (by norm_num) (by linarith only [hpR])

/-- BP-PERT-b#terms,: the full Piece B
height integration and the upwards rounding to 7.6e6 in (4.2). The source
cone/Cauchy-Schwarz bound on the density is an analytic input to this helper. -/
theorem termIIB_integrate_density {p : ℕ} (hp : 2 ≤ p)
    {v L A U lam : ℝ} {F : ℝ → ℝ}
    (hv : 0 ≤ v) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hF : ContinuousOn F (Icc 0 v))
    (hbound : ∀ t ∈ Icc 0 v,
      F t ≤ 64000000*L*A^2*(max 1 U)^(1/10 : ℝ)*lam^2*t^(2*p+7/2 : ℝ)) :
    (∫ t in (0 : ℝ)..v, F t) ≤
      7600000*L*A^2*(max 1 U)^(1/10 : ℝ)*v^3*(lam^2*v^(2*p+3/2 : ℝ)) := by
  have hpR : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  let C := 64000000*L*A^2*(max 1 U)^(1/10 : ℝ)*lam^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hc : ContinuousOn (fun t : ℝ => C*t^(2*p+7/2 : ℝ)) (Icc 0 v) :=
    (continuousOn_id.rpow_const (fun t ht => Or.inr (by positivity))).const_mul _
  have hi := intervalIntegral.integral_mono_on hv
    (hF.intervalIntegrable_of_Icc (μ := volume) hv)
    (hc.intervalIntegrable_of_Icc (μ := volume) hv) hbound
  rw [intervalIntegral.integral_const_mul] at hi
  have hpow := mul_le_mul_of_nonneg_left (termIIB_integral_power hp hv) hC
  have hround : (64000000/(17/2) : ℝ) ≤ 7600000 := by norm_num
  have hscale := mul_le_mul_of_nonneg_right hround
    (show 0 ≤ L*A^2*(max 1 U)^(1/10 : ℝ)*lam^2*v^(2*p+9/2 : ℝ) by positivity)
  have he : v^3*v^(2*p+3/2 : ℝ) = v^(2*p+9/2 : ℝ) := by
    rw [← Real.rpow_natCast v 3]
    change v^(3 : ℝ)*v^(2*p+3/2 : ℝ) = v^(2*p+9/2 : ℝ)
    rw [← Real.rpow_add' hv (by positivity : (3 : ℝ)+(2*p+3/2 : ℝ) ≠ 0)]
    congr 1
    ring
  calc
    _ ≤ _ := hi.trans hpow
    _ ≤ 7600000*L*A^2*(max 1 U)^(1/10 : ℝ)*lam^2*v^(2*p+9/2 : ℝ) := by
      dsimp [C]
      nlinarith only [hscale]
    _ = _ := by
      rw [show 7600000*L*A^2*(max 1 U)^(1/10 : ℝ)*v^3*(lam^2*v^(2*p+3/2 : ℝ)) =
        7600000*L*A^2*(max 1 U)^(1/10 : ℝ)*lam^2*(v^3*v^(2*p+3/2 : ℝ)) by ring,he]

end CriticalCollapse.BpChainB
