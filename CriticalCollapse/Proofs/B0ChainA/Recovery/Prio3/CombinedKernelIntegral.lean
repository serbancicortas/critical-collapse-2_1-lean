module

public import CriticalCollapse.Proofs.RiiOwnerC.PowerKernelIntegral

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3
open Set MeasureTheory RiiOwnerC

/-- Exact four-kernel integration for the cancelled lapse source at paper
L.1802--1813. The matching identity Y=k*m^beta converts the potentially
singular endpoint term into the admissible Y^(n-2)*m^(-1/2) error. -/
theorem combinedThird_kernel_integral (N : ℝ) (hN : 4 ≤ N)
    {X Y m k : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hk : 0 < k)
    (hcurve : Y=k*m^((6*N-1)/(4*N^2))) :
    let q := (2*N-1)/(2*N)
    let beta := (6*N-1)/(4*N^2)
    (∫ x in m..X, x^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+
      x^(-3/2:ℝ)*Y^(N-2)+x^(beta-3/2)*Y^(N-3)) ≤
      (17+8/k)*(X^(3*q+3)+Y^(N-2)*m^(-1/2:ℝ)) := by
  intro q beta
  have hq : 7/8 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ (by positivity : 0 < 2*N)]
    linarith only [hN]
  have hbeta : beta ≤ 3/8 := by
    dsimp [beta]
    rw [div_le_iff₀ (by positivity : 0 < 4*N^2)]
    nlinarith [sq_nonneg (N-4)]
  have hi (a : ℝ) : IntervalIntegrable (fun x => x^a) volume m X := by
    apply ContinuousOn.intervalIntegrable
    exact continuous_id.continuousOn.rpow_const (fun x hx => Or.inl (by
      rw [uIcc_of_le hmX] at hx
      exact (hm.trans_le hx.1).ne'))
  have h0 := powerKernel_integral_upper hm hmX (a:=3*q+2) (by linarith only [hq])
  have h2 := mul_le_mul_of_nonneg_right
    (powerKernel_integral_lower hm hmX (a:=(-3/2:ℝ)) (by norm_num))
    (Real.rpow_nonneg hY.le (N-2))
  have h3 := mul_le_mul_of_nonneg_right
    (powerKernel_integral_lower hm hmX (a:=beta-3/2) (by linarith only [hbeta]))
    (Real.rpow_nonneg hY.le (N-3))
  have hy : m^beta=Y/k := by rw [hcurve,mul_div_cancel_left₀ _ hk.ne']
  have hmPower : m^(beta-1/2)*Y^(N-3)=(1/k)*(Y^(N-2)*m^(-1/2:ℝ)) := by
    rw [show beta-1/2=beta+(-1/2:ℝ) by ring,Real.rpow_add hm,hy]
    have he : Y^(N-2)=Y*Y^(N-3) := by
      conv_rhs => lhs; rw [← Real.rpow_one Y]
      rw [← Real.rpow_add hY]
      congr 1
      ring
    rw [he]
    ring
  rw [show (-3/2:ℝ)+1=(-1/2:ℝ) by norm_num] at h2
  rw [show beta-3/2+1=beta-1/2 by ring] at h3
  have h3' : (∫ x in m..X, x^(beta-3/2))*Y^(N-3) ≤
      (8/k)*(Y^(N-2)*m^(-1/2:ℝ)) := by
    apply h3.trans_eq
    rw [show 8*m^(beta-1/2)*Y^(N-3)=8*(m^(beta-1/2)*Y^(N-3)) by ring,hmPower]
    ring
  have hconst : (X-m)*(Y^(N-2)*m^(-1/2:ℝ)) ≤ Y^(N-2)*m^(-1/2:ℝ) := by
    have hx : X-m ≤ 1 := by linarith only [hX1,hm]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hx
      (show 0 ≤ Y^(N-2)*m^(-1/2:ℝ) by positivity)
  rw [intervalIntegral.integral_add
      (((hi (3*q+2)).add intervalIntegrable_const).add ((hi (-3/2)).mul_const (Y^(N-2))))
      ((hi (beta-3/2)).mul_const (Y^(N-3))),
    intervalIntegral.integral_add ((hi (3*q+2)).add intervalIntegrable_const)
      ((hi (-3/2)).mul_const (Y^(N-2))),
    intervalIntegral.integral_add (hi (3*q+2)) intervalIntegrable_const]
  simp only [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_mul_const]
  have H := add_le_add (add_le_add (add_le_add h0 hconst) h2) h3'
  simp only [mul_assoc] at H ⊢
  apply H.trans
  have ht : 0 ≤ X^(3*q+3) := by positivity
  have ht' : 0 ≤ Y^(N-2)*m^(-1/2:ℝ) := by positivity
  have he : 3*q+2+1=3*q+3 := by ring
  rw [he]
  nlinarith only [ht,ht',mul_nonneg (by positivity : 0 ≤ 8/k) ht]

/-- Literal horizontal-integral estimate for the cancelled lapse source
at arXiv v1 L.1861--1813, from the four source-kernel weights. -/
theorem combinedThird_integral_bound (N : ℝ) (hN : 4 ≤ N)
    {u a Y k C : ℝ} {g : ℝ → ℝ} (hua : u ≤ a) (ha : a < 0)
    (hu1 : |u| ≤ 1) (hY : 0 < Y) (hk : 0 < k) (hC : 0 ≤ C)
    (hcurve : Y=k*|a|^((6*N-1)/(4*N^2)))
    (hbound : ∀ t ∈ Icc u a,
      let q := (2*N-1)/(2*N); let beta := (6*N-1)/(4*N^2);
      |g t| ≤ C*((-t)^(3*q+2)+Y^(N-2)*|a|^(-1/2:ℝ)+
        (-t)^(-3/2:ℝ)*Y^(N-2)+(-t)^(beta-3/2)*Y^(N-3))) :
    let q := (2*N-1)/(2*N)
    |∫ t in a..u, g t| ≤ C*(17+8/k)*(|u|^(3*q+3)+Y^(N-2)*|a|^(-1/2:ℝ)) := by
  intro q
  let beta := (6*N-1)/(4*N^2)
  let m := |a|
  let f := fun x : ℝ => x^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+
    x^(-3/2:ℝ)*Y^(N-2)+x^(beta-3/2)*Y^(N-3)
  have hu : u < 0 := hua.trans_lt ha
  have hm : 0 < m := abs_pos.mpr ha.ne
  have hX : 0 < |u| := abs_pos.mpr hu.ne
  have hmX : m ≤ |u| := by dsimp [m]; rw [abs_of_neg ha,abs_of_neg hu]; linarith only [hua]
  have hpow (s : ℝ) : ContinuousOn (fun t : ℝ => (-t)^s) (uIcc u a) :=
    continuous_neg.continuousOn.rpow_const (fun t ht => Or.inl (by
      rw [uIcc_of_le hua] at ht
      linarith [ht.2]))
  have hc : ContinuousOn (fun t => C*f (-t)) (uIcc u a) := by dsimp only [f]; fun_prop
  have hmaj := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) (f:=g) hua
    (Filter.Eventually.of_forall (fun t ht => by
      simpa only [Real.norm_eq_abs] using hbound t ⟨ht.1.le,ht.2⟩)) hc.intervalIntegrable
  change ‖∫ t in u..a, g t‖ ≤ ∫ t in u..a, C*f (-t) at hmaj
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_neg,
    show -a=m from (abs_of_neg ha).symm,show -u=|u| from (abs_of_neg hu).symm] at hmaj
  have H := combinedThird_kernel_integral N hN hX hu1 hY hm hmX hk hcurve
  change (∫ x in m..|u|, f x) ≤ (17+8/k)*(|u|^(3*q+3)+Y^(N-2)*m^(-1/2:ℝ)) at H
  rw [intervalIntegral.integral_symm u a,abs_neg]
  simpa only [Real.norm_eq_abs,mul_assoc] using hmaj.trans (mul_le_mul_of_nonneg_left H hC)

end CriticalCollapse.B0ChainARecovery.Prio3
