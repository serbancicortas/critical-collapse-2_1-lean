module

public import CriticalCollapse.Proofs.RiiOwnerC.ScalarThirdKernel

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set MeasureTheory

/-- Quantitative integral comparison for graph node RII-D3PHI
(RII-MAIN-GAPS 7.4): a pointwise six-group source estimate yields all three
printed I3 powers, with an explicit coefficient fixed before the coordinates.
This is an analytic helper; its kernel premise is proved from source jets
in the separate source adapter. -/
theorem scalarThird_integral_bound (N : ℝ) (hN : 4 ≤ N)
    {u a Y K C : ℝ} {g : ℝ → ℝ} (hua : u ≤ a) (ha : a < 0)
    (hu1 : |u| ≤ 1) (hY : 0 < Y) (hK : 0 < K) (hC : 0 ≤ C)
    (hcurve : Y ≤ K * |a| ^ ((6*N-1)/(4*N^2)))
    (hbound : ∀ t ∈ Icc u a, let q := (2*N-1)/(2*N); let m := |a|;
      |g t| ≤ C * ((-t) ^ (-7/2 : ℝ) * ((-t)^(q+2)+Y^(2*N-1))^3 +
        3*(-t)^(-5/2:ℝ)*((-t)^(q+2)+Y^(2*N-1))*
          ((-t)^(2*q+3)+(-t)^(q+2)*Y^(N-1)*m^(-1/2:ℝ)+Y^(2*N-2)) +
        (-t)^(-3/2:ℝ)*((-t)^(q+2)+Y^(2*N-1))^2*((-t)^q+Y^(N-1)*(-t)^(-3/2:ℝ)) +
        (-t)^(-3/2:ℝ)*((-t)^(3*q+4)+(-t)^(q+2)*Y^(N-2)*m^(-1/2:ℝ)+Y^(2*N-3)) +
        2*(-t)^(-1/2:ℝ)*((-t)^(2*q+3)+(-t)^(q+2)*Y^(N-1)*m^(-1/2:ℝ)+Y^(2*N-2))*
          ((-t)^q+Y^(N-1)*(-t)^(-3/2:ℝ)) +
        (-t)^(-1/2:ℝ)*((-t)^(q+2)+Y^(2*N-1))*((-t)^(2*q+1)+Y^(N-2)*(-t)^(-3/2:ℝ)))) :
    let q := (2*N-1)/(2*N)
    |∫ t in a..u, g t| ≤ C * 424 * (1+K)^(6*N) *
      (|u|^(3*q+7/2) + Y^(2*N-3)*|a|^(-1:ℝ) +
        |u|^(q+3/2)*Y^(N-2)*|a|^(-1/2:ℝ)) := by
  intro q
  let m := |a|
  let f := fun x : ℝ => x ^ (-7/2 : ℝ) * (x^(q+2)+Y^(2*N-1))^3 +
        3*x^(-5/2:ℝ)*(x^(q+2)+Y^(2*N-1))*
          (x^(2*q+3)+x^(q+2)*Y^(N-1)*m^(-1/2:ℝ)+Y^(2*N-2)) +
        x^(-3/2:ℝ)*(x^(q+2)+Y^(2*N-1))^2*(x^q+Y^(N-1)*x^(-3/2:ℝ)) +
        x^(-3/2:ℝ)*(x^(3*q+4)+x^(q+2)*Y^(N-2)*m^(-1/2:ℝ)+Y^(2*N-3)) +
        2*x^(-1/2:ℝ)*(x^(2*q+3)+x^(q+2)*Y^(N-1)*m^(-1/2:ℝ)+Y^(2*N-2))*
          (x^q+Y^(N-1)*x^(-3/2:ℝ)) +
        x^(-1/2:ℝ)*(x^(q+2)+Y^(2*N-1))*(x^(2*q+1)+Y^(N-2)*x^(-3/2:ℝ))
  have hu : u < 0 := hua.trans_lt ha
  have hm : 0 < m := abs_pos.2 ha.ne
  have hX : 0 < |u| := abs_pos.2 hu.ne
  have hmX : m ≤ |u| := by dsimp [m]; rw [abs_of_neg ha, abs_of_neg hu]; linarith only [hua]
  have hpow (s : ℝ) : ContinuousOn (fun t : ℝ => (-t)^s) (uIcc u a) :=
    continuous_neg.continuousOn.rpow_const (fun t ht => Or.inl (by
      rw [uIcc_of_le hua] at ht
      linarith [ht.2]))
  have hc : ContinuousOn (fun t => C*f (-t)) (uIcc u a) := by
    dsimp only [f]
    fun_prop
  have hmaj := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := g) hua
    (Filter.Eventually.of_forall (fun t ht => by
      simpa only [Real.norm_eq_abs] using hbound t ⟨ht.1.le,ht.2⟩)) hc.intervalIntegrable
  change ‖∫ t in u..a, g t‖ ≤ ∫ t in u..a, C*f (-t) at hmaj
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_neg,
    show -a = m from (abs_of_neg ha).symm,
    show -u = |u| from (abs_of_neg hu).symm] at hmaj
  have hki := scalarThird_kernel_integral N hN hX hu1 hY hm hmX hK hcurve
  change (∫ x in m..|u|, f x) ≤ 424*(1+K)^(6*N)*
    (|u|^(3*q+7/2)+Y^(2*N-3)*m^(-1:ℝ)+|u|^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ)) at hki
  have hnrm : |∫ t in a..u, g t| = |∫ t in u..a, g t| := by
    rw [intervalIntegral.integral_symm u a, abs_neg]
  rw [hnrm]
  have H := hmaj.trans (mul_le_mul_of_nonneg_left hki hC)
  simpa only [Real.norm_eq_abs, mul_assoc] using H

end CriticalCollapse.RiiOwnerC
