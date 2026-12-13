module

public import CriticalCollapse.Proofs.Rii153.XiUniqueness

@[expose] public section

namespace CriticalCollapse.Rii153

open Set RiiX2

/-- The source unknown xi_a=gamma_a/gamma_{C,a}, arXiv v1 L.1401–1404.
Both gamma carriers are the literal source formulas. -/
noncomputable def xiA (L q : ℝ) (p : ℝ × ℝ) : ℝ :=
  gammaA L q p / curveGamma L (regionAlpha q) p.1

/-- Graph node RII-GA (RII-MAIN-GAPS §3(ii), source L.1367–1378):
the source xi quotient has the normalized integrating-factor expression. -/
theorem xiA_factor {L q u v : ℝ} (hL : 0 < L) (hq : 0 < q)
    (hv : v < 0) (hu : u ≤ curveU L q v) :
    xiA L q (u,v) = L / 4 * explicitFactor q (regionAlpha q) (fun _ => 0)
      (curveU L q v) u / sourceG L q (fun _ => 0) v u := by
  let α := regionAlpha q
  let h := |u| ^ (2 - α) / (2 - α)
  let W := |u| ^ (-q) * Real.exp (-h)
  let H := explicitFactor q α (fun _ => 0) (curveU L q v) u
  have hun := hu.trans_lt (curveU_neg hL hv)
  have hX : 0 < |u| := abs_pos.mpr hun.ne
  have hG := riiR42b_sourceG_pos (I := fun _ => 0) hL hq hv hu
  have hΓ : 0 < curveGamma L α u := by dsimp [curveGamma]; positivity
  have hp : |u| ^ (-α) * |u| ^ (-q) * |u| ^ (q + α) = 1 := by
    rw [← Real.rpow_add hX,← Real.rpow_add hX]
    convert Real.rpow_zero |u| using 1
    congr 1
    ring
  have he : Real.exp (-h) * Real.exp h = 1 := by rw [← Real.exp_add]; simp
  have hnorm : curveGamma L α u * W * (L / 4 * H) = 1 := by
    calc
      _ = (4 / L * (L / 4)) * (|u| ^ (-α) * |u| ^ (-q) * |u| ^ (q + α)) *
          (Real.exp (-h) * Real.exp h) := by
        simp only [curveGamma,W,H,explicitFactor,errorPrimitive,intervalIntegral.integral_zero,add_zero]
        ring
      _ = 1 := by rw [hp,he]; field_simp
  have hfac := riiGa_factor L q u v
  change (gammaA L q (u,v))⁻¹ = W * sourceG L q (fun _ => 0) v u at hfac
  unfold xiA
  apply (div_eq_div_iff hΓ.ne' hG.ne').2
  have hmul : gammaA L q (u,v) * (W * sourceG L q (fun _ => 0) v u) = 1 := by
    rw [← hfac]; exact mul_inv_cancel₀ (riiGa_pos hL hq hv hu).ne'
  linear_combination (L / 4 * H * curveGamma L α u) * hmul -
    (gammaA L q (u,v) * sourceG L q (fun _ => 0) v u) * hnorm

/-- Graph node RII-GA (RII-MAIN-GAPS §3(ii), arXiv v1 L.1397):
the explicit normalized unknown has its prescribed unit value on C. -/
theorem xiA_onCurve {L q v : ℝ} (hL : 0 < L) (hq : 0 < q) (hv : v < 0) :
    xiA L q (curveU L q v,v) = 1 := by
  rw [xiA_factor hL hq hv le_rfl,sourceG_eq_normalized hL hq hv]
  simp only [normalizedG,intervalIntegral.integral_same,sub_zero]
  exact div_self (mul_ne_zero (div_ne_zero hL.ne' (by norm_num))
    (mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr (curveU_neg hL hv).ne) _) (Real.exp_pos _)).ne')

/-- Graph node RII-GA (RII-MAIN-GAPS §3(ii), source L.1367):
the closed formula solves the source xi ODE on each closed source slice.
Only derivatives within that slice are asserted, including its endpoints. -/
theorem xiA_ode {L q a v : ℝ} (hL : 0 < L) (hq : 0 < q) (hq1 : q < 1)
    (hv : v < 0) (_ha : a ≤ curveU L q v) :
    ∀ u ∈ Icc a (curveU L q v), HasDerivWithinAt (fun t => xiA L q (t,v))
      (|u|⁻¹ * xiA L q (u,v) *
        ((xiA L q (u,v) - 1) * |u| ^ (2 - regionAlpha q) - q - regionAlpha q))
      (Icc a (curveU L q v)) u := by
  intro u hu
  let I := Icc a (curveU L q v)
  let H := explicitFactor q (regionAlpha q) (fun _ => 0) (curveU L q v)
  let G := sourceG L q (fun _ => 0) v
  have hs := curveU_neg (q := q) hL hv
  have hun := hu.2.trans_lt hs
  have hX : 0 < |u| := abs_pos.mpr hun.ne
  have hG : G u ≠ 0 := (riiR42b_sourceG_pos hL hq hv hu.2).ne'
  have hα := (regionAlpha_lt_two hq hq1).ne
  have hH := explicitFactor_hasDerivWithinAt (q := q) (I := fun _ => 0) hs hα continuousOn_const hu
  have hdG := (riiGa_G_hasDerivAt (L := L) (u := u) (v := v) hq hq1).hasDerivWithinAt (s := I)
  have hd := (hH.const_mul (L / 4)).div hdG hG
  have he : EqOn (fun t => xiA L q (t,v)) (fun t => L / 4 * H t / G t) I :=
    fun t ht => xiA_factor hL hq hv ht.2
  apply (hd.congr_of_mem he hu).congr_deriv
  have hx := xiA_factor hL hq hv hu.2
  have hkernel := explicitFactor_mul_power (q := q) (α := regionAlpha q)
    (I := fun _ => 0) (s := curveU L q v) hun
  have hp : |u| ^ (1 - regionAlpha q) = |u| ^ (2 - regionAlpha q) / |u| := by
    convert Real.rpow_sub_one hX.ne' (2 - regionAlpha q) using 1
    congr 1
    ring
  dsimp [H,G,reciprocalCoefficient,gfCoefficient] at hx ⊢
  simp only [add_zero] at *
  rw [hx]
  simp only [solutionKernel,errorPrimitive,intervalIntegral.integral_zero,add_zero] at hkernel
  rw [hp] at hkernel
  dsimp [G] at hG
  field_simp [hG,hX.ne'] at hkernel ⊢
  linear_combination -L * explicitFactor q (regionAlpha q) (fun _ => 0) (curveU L q v) u * hkernel

end CriticalCollapse.Rii153
