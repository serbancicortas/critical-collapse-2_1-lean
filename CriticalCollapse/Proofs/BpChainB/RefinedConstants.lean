module

public import CriticalCollapse.Proofs.BpChainB.Region

@[expose] public section
namespace CriticalCollapse.BpChainB

/-- BP-PERT-a#du-r,: the numerical bound
on exp(1/2) used in both source coefficients. -/
theorem exp_half_le : Real.exp (1 / 2 : ℝ) ≤ 33 / 20 := by
  have he : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h := Real.exp_one_lt_d9
  have hp := Real.exp_pos (1 / 2 : ℝ)
  nlinarith

/-- BP-PERT-a#du-r (L.310-313): the exact six-term linear coefficient
is absorbed by the source K₄₁. Deriving those six terms remains separate. -/
theorem bpPertA_duR_K41 {L U A v vs : ℝ}
    (hL : 0 ≤ L) (hU : 0 < U) (hA : 0 ≤ A)
    (hv : 0 ≤ v) (hv1 : v ≤ 1) (hvs : 0 ≤ vs) (hvs1 : vs ≤ 1) :
    Real.sqrt (2 * A) * L ^ (3 / 2 : ℝ) *
      (3200 / U * v * vs + (525 / 2 : ℝ) * U * v + 4000 * Real.exp (1 / 2 : ℝ) * vs) ≤
        K41 L U A := by
  have hvvs : v * vs ≤ 1 := by nlinarith only [mul_le_mul hv1 hvs1 hvs zero_le_one]
  have hfirst := mul_le_mul_of_nonneg_left hvvs (show 0 ≤ 3200 / U by positivity)
  have hsecond := mul_le_mul_of_nonneg_left hv1 (show 0 ≤ (525 / 2 : ℝ) * U by positivity)
  have hthird := mul_le_mul_of_nonneg_left hvs1 (show 0 ≤ 4000 * Real.exp (1 / 2 : ℝ) by positivity)
  have hcoef : 3200 / U * v * vs + (525 / 2 : ℝ) * U * v +
      4000 * Real.exp (1 / 2 : ℝ) * vs ≤ 3200 / U + 263 * U + 6600 := by
    nlinarith only [hfirst, hsecond, hthird, exp_half_le, hU]
  exact mul_le_mul_of_nonneg_left hcoef (by positivity)

/-- BP-PERT-a#du-r (L.310-313): the exact quadratic coefficient is
absorbed by the source K₄₂, uniformly in λ and p. -/
theorem bpPertA_duR_K42 {L U v : ℝ}
    (hL : 0 ≤ L) (hU : 0 ≤ U) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    L * ((100 / 7 : ℝ) * v ^ 2 +
      ((25 / 3 : ℝ) + (50 / 3 : ℝ) * Real.exp (1 / 2 : ℝ)) * U * v) ≤ K42 L U := by
  have hv2 : v ^ 2 ≤ 1 := by nlinarith
  have hcoef : (25 / 3 : ℝ) + (50 / 3 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 36 := by
    linarith only [exp_half_le]
  have hprod : U * v ≤ U := by nlinarith only [mul_le_mul_of_nonneg_left hv1 hU]
  have hp := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hU hv)
  have hinner : (100 / 7 : ℝ) * v ^ 2 +
      ((25 / 3 : ℝ) + (50 / 3 : ℝ) * Real.exp (1 / 2 : ℝ)) * U * v ≤ 15 + 36 * U := by
    nlinarith only [hv2, hp, hprod]
  exact mul_le_mul_of_nonneg_left hinner hL

/-- BP-PERT-a#du-phi (L.328-344): adding Z₁-Z₄ gives the 1.001
coefficient used in K₅; no intermediate integral bound is assumed as a node proof. -/
theorem bpPertA_duPhi_collect {F Z1 Z2 Z3 Z4 alpha beta : ℝ}
    (halpha : 0 ≤ alpha) (hF : F ≤ (1 / 2 : ℝ) * (Z1 + Z2 + Z3 + Z4))
    (h1 : Z1 ≤ alpha) (h2 : Z2 ≤ Z1 / 2000) (h3 : Z3 ≤ beta) (h4 : Z4 ≤ 10) :
    F ≤ (1 / 2 : ℝ) * ((1001 / 1000 : ℝ) * alpha + beta + 10) := by
  linarith

end CriticalCollapse.BpChainB
