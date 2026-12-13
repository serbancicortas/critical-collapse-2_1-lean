module

public import CriticalCollapse.Proofs.B0x287.Radius

@[expose] public section

namespace CriticalCollapse.CovRootA

open Set Filter Topology B0 B0x287

/-- Graph node COV-GAUGE#centre-profile, source chart
calculus: V_Gamma has a positive classical derivative and the inverse chart
Jacobian J=2n|V_Gamma|^(2n-1) satisfies J V_Gamma'=1. -/
theorem centreChartJacobian {n : ℕ} (hn : 4 ≤ n) {u : ℝ} (hu : u < 0) :
    let J := 2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)
    0 < J ∧ HasDerivAt (b0VGamma n) (deriv (b0VGamma n) u) u ∧
      J * deriv (b0VGamma n) u = 1 := by
  intro J
  have hVG : b0VGamma n u < 0 := b0Vchart_neg hu
  have hJ : 0 < J := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr hVG.ne) _)
  have hv := ((hasDerivAt_abs_neg hu).rpow_const
    (p := 1 / (2 * (n : ℝ))) (Or.inl (abs_pos.mpr hu.ne).ne')).neg
  have hd : HasDerivAt (b0VGamma n) (deriv (b0VGamma n) u) u :=
    (show DifferentiableAt ℝ (b0VGamma n) u from hv.differentiableAt).hasDerivAt
  have hi : HasDerivAt (b0vOfV n) J (b0VGamma n u) := by
    change HasDerivAt (fun y : ℝ => -(|y| ^ (2 * (n : ℝ)))) J (b0VGamma n u)
    convert ((hasDerivAt_abs_neg hVG).rpow_const
      (p := 2 * (n : ℝ)) (Or.inl (abs_pos.mpr hVG.ne).ne')).neg using 1 <;>
      (try dsimp only [b0vOfV, J]) <;> ring
  have hcomp : HasDerivAt (fun x : ℝ => x) (J * deriv (b0VGamma n) u) u := by
    apply (hi.comp u hd).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hu] with x hx
    exact (b0vOfV_b0Vchart hn hx).symm
  exact ⟨hJ, hd, by simpa using hcomp.deriv.symm⟩

end CriticalCollapse.CovRootA
