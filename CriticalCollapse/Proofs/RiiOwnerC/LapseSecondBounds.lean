module

public import CriticalCollapse.Proofs.RiiOwnerC.LapseSecondKernel
public import CriticalCollapse.Proofs.RiiOwnerC.LapseSourceIdentities
public import CriticalCollapse.Proofs.RiiOwnerC.RadialPolynomialBounds

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set MeasureTheory

/-- Coefficient assembly for #lapse-second-derivatives, arXiv v1 L.1811:
the literal differentiated source is controlled by its five printed weights. -/
theorem lapseSecond_polynomial_bound {L O lv pu pv puv pvv B X Y m q N : ℝ}
    (hB : 1 ≤ B) (hX : 0 < X) (hY : 0 < Y) (hm : 0 < m)
    (hL : |L| ≤ B) (hO : |O| ≤ B*X^q)
    (hlv : |lv| ≤ B*(X^(q+1)+Y^(N-1)*m^(-1/2:ℝ)))
    (hpu : |pu| ≤ B*X^(-1:ℝ))
    (hpv : |pv| ≤ B*(X^(q+1)+Y^(N-1)*X^(-1/2:ℝ)))
    (hpuv : |puv| ≤ B*(X^q+Y^(N-1)*X^(-3/2:ℝ)))
    (hpvv : |pvv| ≤ B*(X^(2*q+2)+Y^(N-2)*X^(-1/2:ℝ))) :
    |L*O*lv-puv*pv-pu*pvv| ≤ 3*B^3 *
      (X^(2*q+1) + X^q*Y^(N-1)*m^(-1/2:ℝ) +
        X^(-2:ℝ)*Y^(2*N-2) + 2*X^(q-1/2)*Y^(N-1) +
        X^(-3/2:ℝ)*Y^(N-2)) := by
  have hB0 : 0 ≤ B := by linarith
  have hB23 : B^2 ≤ B^3 := by nlinarith only [mul_nonneg (sq_nonneg B) (sub_nonneg.2 hB)]
  calc
    _ ≤ |L| *|O| *|lv| + |puv| *|pv| + |pu| *|pvv| := by
      have h1 := abs_sub (L*O*lv-puv*pv) (pu*pvv)
      have h2 := abs_sub (L*O*lv) (puv*pv)
      simp only [abs_mul] at h1 h2
      linarith only [h1,h2]
    _ ≤ B*(B*X^q)*(B*(X^(q+1)+Y^(N-1)*m^(-1/2:ℝ))) +
        (B*(X^q+Y^(N-1)*X^(-3/2:ℝ)))*(B*(X^(q+1)+Y^(N-1)*X^(-1/2:ℝ))) +
        (B*X^(-1:ℝ))*(B*(X^(2*q+2)+Y^(N-2)*X^(-1/2:ℝ))) := by gcongr
    _ = B^3*(X^q*(X^(q+1)+Y^(N-1)*m^(-1/2:ℝ))) +
        B^2*((X^q+Y^(N-1)*X^(-3/2:ℝ))*(X^(q+1)+Y^(N-1)*X^(-1/2:ℝ)) +
          X^(-1:ℝ)*(X^(2*q+2)+Y^(N-2)*X^(-1/2:ℝ))) := by ring
    _ ≤ B^3*(X^q*(X^(q+1)+Y^(N-1)*m^(-1/2:ℝ))) +
        B^3*((X^q+Y^(N-1)*X^(-3/2:ℝ))*(X^(q+1)+Y^(N-1)*X^(-1/2:ℝ)) +
          X^(-1:ℝ)*(X^(2*q+2)+Y^(N-2)*X^(-1/2:ℝ))) := by gcongr
    _ = B^3*(3*X^(2*q+1)+X^q*Y^(N-1)*m^(-1/2:ℝ)+
        X^(-2:ℝ)*Y^(2*N-2)+2*X^(q-1/2)*Y^(N-1)+X^(-3/2:ℝ)*Y^(N-2)) := by
      have he1 : X^(2*q+1) = X^q*X^q*X := by
        rw [← Real.rpow_add hX, ← Real.rpow_add_one hX.ne']
        congr 1; ring
      have he2 : X^(2*q+2) = X^q*X^q*X^2 := by
        rw [← Real.rpow_add hX, ← Real.rpow_natCast X 2, ← Real.rpow_add hX]
        congr 1; ring
      have he3 : X^(-3/2:ℝ) = X⁻¹*X^(-1/2:ℝ) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hX]
        norm_num
      have he4 : X^(-2:ℝ) = X⁻¹*X⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hX]
        norm_num
      have he5 : Y^(2*N-2) = Y^(N-1)*Y^(N-1) := by
        rw [← Real.rpow_add hY]
        congr 1; ring
      have he6 : X^(q-1/2) = X^q*X^(-1/2:ℝ) := by
        rw [← Real.rpow_add hX]
        congr 1; ring
      rw [he1,he2,he3,he4,he5,he6,Real.rpow_add_one hX.ne',Real.rpow_neg_one]
      have hh : X^(-1/2:ℝ)*X^(-1/2:ℝ) = X⁻¹ := by
        rw [← Real.rpow_add hX]; norm_num [Real.rpow_neg_one]
      field_simp [hX.ne'] at hh ⊢
      linear_combination (Y^(N-1))^2 * hh
    _ ≤ _ := by
      have hslack : 0 ≤ B^3*(2*(X^q*Y^(N-1)*m^(-1/2:ℝ)) +
        2*(X^(-2:ℝ)*Y^(2*N-2)) + 4*(X^(q-1/2)*Y^(N-1)) +
        2*(X^(-3/2:ℝ)*Y^(N-2))) := by positivity
      nlinarith only [hslack]

/-- Integral estimate for #lapse-second-derivatives, arXiv v1 L.1813:
the five source monomials give the exact two printed powers. -/
theorem lapseSecond_integral_bound (N : ℝ) (hN : 4 ≤ N)
    {u a Y K C : ℝ} {g : ℝ → ℝ} (hua : u ≤ a) (ha : a < 0)
    (hu1 : |u| ≤ 1) (hY : 0 < Y) (hK : 0 < K) (hC : 0 ≤ C)
    (hcurve : Y ≤ K*|a|^((6*N-1)/(4*N^2)))
    (hbound : ∀ t ∈ Icc u a, let q := (2*N-1)/(2*N);
      |g t| ≤ C*((-t)^(2*q+1) + (-t)^q*Y^(N-1)*|a|^(-1/2:ℝ) +
        (-t)^(-2:ℝ)*Y^(2*N-2) + 2*(-t)^(q-1/2)*Y^(N-1) +
        (-t)^(-3/2:ℝ)*Y^(N-2))) :
    let q := (2*N-1)/(2*N)
    |∫ t in a..u, g t| ≤ C*48*(1+K)^(2*N)*
      (|u|^(2*q+2)+Y^(N-2)*|a|^(-1/2:ℝ)) := by
  intro q
  let m := |a|
  let f := fun x : ℝ => x^(2*q+1)+x^q*Y^(N-1)*m^(-1/2:ℝ)+
    x^(-2:ℝ)*Y^(2*N-2)+2*x^(q-1/2)*Y^(N-1)+x^(-3/2:ℝ)*Y^(N-2)
  have hu : u < 0 := hua.trans_lt ha
  have hm : 0 < m := abs_pos.2 ha.ne
  have hX : 0 < |u| := abs_pos.2 hu.ne
  have hmX : m ≤ |u| := by dsimp [m]; rw [abs_of_neg ha,abs_of_neg hu]; linarith
  have hpow (s : ℝ) : ContinuousOn (fun t : ℝ => (-t)^s) (uIcc u a) :=
    continuous_neg.continuousOn.rpow_const (fun t ht => Or.inl (by
      rw [uIcc_of_le hua] at ht
      linarith [ht.2]))
  have hc : ContinuousOn (fun t => C*f (-t)) (uIcc u a) := by
    dsimp only [f]; fun_prop
  have hmaj := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := g) hua
    (Filter.Eventually.of_forall (fun t ht => by
      simpa only [Real.norm_eq_abs] using hbound t ⟨ht.1.le,ht.2⟩)) hc.intervalIntegrable
  change ‖∫ t in u..a, g t‖ ≤ ∫ t in u..a, C*f (-t) at hmaj
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_neg,
    show -a = m from (abs_of_neg ha).symm,
    show -u = |u| from (abs_of_neg hu).symm] at hmaj
  have hki := lapseSecond_kernel_integral N hN hX hu1 hY hm hmX hK hcurve
  dsimp only at hki
  rw [← show q = (2*N-1)/(2*N) from rfl] at hki
  simp only [Real.rpow_zero,mul_one,one_mul] at hki
  have hki' : (∫ x in m..|u|, f x) ≤ 48*(1+K)^(2*N)*
      (|u|^(2*q+2)+Y^(N-2)*m^(-1/2:ℝ)) := by
    simpa only [show 1+2*q=2*q+1 by ring, show -1+N=N-1 by ring,
      show -2+2*N=2*N-2 by ring, show (-1/2:ℝ)+q=q-1/2 by ring,
      show -2+N=N-2 by ring, mul_assoc, f] using hki
  have hnrm : |∫ t in a..u, g t| = |∫ t in u..a, g t| := by
    rw [intervalIntegral.integral_symm u a, abs_neg]
  rw [hnrm]
  have H := hmaj.trans (mul_le_mul_of_nonneg_left hki' hC)
  simpa only [Real.norm_eq_abs,mul_assoc] using H

end CriticalCollapse.RiiOwnerC
