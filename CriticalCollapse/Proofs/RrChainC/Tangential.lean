module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set

/-- Graph node RR-F1-L4 (RR-F1-DOWNSTREAM §4(i)): on the fixed
incoming edge the two lapse logarithms differ by exactly one constant. -/
theorem rrF1L4_lapseConstant {S : Set ℝ} {O : ℝ → ℝ} {Jhat Jtilde : ℝ}
    (hhat : 0 < Jhat) (htilde : 0 < Jtilde) (hO : ∀ u ∈ S, 0 < O u) :
    EqOn (fun u => Real.log (O u/Jtilde))
      (fun u => Real.log (Jhat/Jtilde) + Real.log (O u/Jhat)) S := by
  intro u hu
  dsimp only
  rw [Real.log_div (hO u hu).ne' htilde.ne', Real.log_div hhat.ne' htilde.ne',
    Real.log_div (hO u hu).ne' hhat.ne']
  ring

/-- Graph node RR-F1-L4 (RR-F1-DOWNSTREAM §4(i)): every positive-order
u-tangential derivative of the lapse logarithm agrees in the two charts.
The statement includes one-sided derivatives at the incoming-edge endpoints. -/
theorem rrF1L4_tangentialJets {S : Set ℝ} {O : ℝ → ℝ} {Jhat Jtilde : ℝ}
    (hhat : 0 < Jhat) (htilde : 0 < Jtilde) (hO : ∀ u ∈ S, 0 < O u)
    {u : ℝ} (hu : u ∈ S) {j : ℕ} (hj : 0 < j) :
    iteratedDerivWithin j (fun x => Real.log (O x/Jtilde)) S u =
      iteratedDerivWithin j (fun x => Real.log (O x/Jhat)) S u := by
  rw [iteratedDerivWithin_congr (rrF1L4_lapseConstant hhat htilde hO) hu,
    iteratedDerivWithin_const_add hj]

/-- Graph node RR-F1-L4 (RR-F1-DOWNSTREAM §4(ii)): the permitted
first-transversal radius and scalar data transfer using only the bounded
first Jacobians. No higher transversal datum is involved. -/
theorem rrF1L4_firstTransversal {Jhat Jtilde K fV : ℝ}
    (hhat : (1/2 : ℝ) ≤ Jhat) (htilde0 : 0 ≤ Jtilde) (htilde : Jtilde ≤ K) :
    |Jtilde*fV| ≤ 2*K*|Jhat*fV| := by
  have hhat0 : 0 ≤ Jhat := by linarith
  have hK : 0 ≤ K := htilde0.trans htilde
  rw [abs_mul, abs_mul, abs_of_nonneg htilde0, abs_of_nonneg hhat0]
  have h := mul_le_mul_of_nonneg_left hhat hK
  have hcoef : Jtilde ≤ 2*K*Jhat := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hcoef (abs_nonneg fV)]

end CriticalCollapse.RrChainC
