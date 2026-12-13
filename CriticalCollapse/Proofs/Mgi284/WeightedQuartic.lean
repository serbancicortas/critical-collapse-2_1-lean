module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set MeasureTheory

/-- Graph node `MG-H1-IMP#weighted-energy`:
the weighted quartic integration by parts, with its nonpositive radial gamma
term discarded using gamma'≥0. The formulas substitute ψ=r^(3/2)X, so all
quartic densities extend continuously to the centre. -/
theorem mgH1Imp_quartic_radial {R ρ L : ℝ} {X Xr g gr : ℝ → ℝ}
    (hR : 0 < R) (hρ : ρ < 1) (hL : 0 ≤ L)
    (hX : ∀ x ∈ Icc 0 R, HasDerivWithinAt X (Xr x) (Icc 0 R) x)
    (hXr : ContinuousOn Xr (Icc 0 R))
    (hg : ∀ x ∈ Icc 0 R, HasDerivWithinAt g (gr x) (Icc 0 R) x)
    (hgr : ContinuousOn gr (Icc 0 R)) (hgrn : ∀ x ∈ Icc 0 R, 0 ≤ gr x) :
    (∫ x in 0..R, L * g x * x ^ (4 - ρ) * X x ^ 3 * (3 / 2 * X x + x * Xr x)) =
      L * g R * R ^ (5 - ρ) * X R ^ 4 / 4 +
      (1 + ρ) * (∫ x in 0..R, L * g x * x ^ (4 - ρ) * X x ^ 4 / 4) -
      (∫ x in 0..R, L * gr x * x ^ (5 - ρ) * X x ^ 4 / 4) ∧
    (∫ x in 0..R, L * g x * x ^ (4 - ρ) * X x ^ 3 * (3 / 2 * X x + x * Xr x)) ≤
      L * g R * R ^ (5 - ρ) * X R ^ 4 / 4 +
      (1 + ρ) * (∫ x in 0..R, L * g x * x ^ (4 - ρ) * X x ^ 4 / 4) := by
  let F := fun x => L * g x * x ^ (5 - ρ) * X x ^ 4 / 4
  let A := fun x => L * g x * x ^ (4 - ρ) * X x ^ 3 * (3 / 2 * X x + x * Xr x)
  let B := fun x => L * g x * x ^ (4 - ρ) * X x ^ 4 / 4
  let C := fun x => L * gr x * x ^ (5 - ρ) * X x ^ 4 / 4
  let Fp := fun x => A x - (1 + ρ) * B x + C x
  have hXc : ContinuousOn X (Icc 0 R) := fun x hx => (hX x hx).continuousWithinAt
  have hgc : ContinuousOn g (Icc 0 R) := fun x hx => (hg x hx).continuousWithinAt
  have hpow4 : ContinuousOn (fun x : ℝ => x ^ (4 - ρ)) (Icc 0 R) :=
    continuousOn_id.rpow_const (fun _ _ => Or.inr (by linarith))
  have hpow5 : ContinuousOn (fun x : ℝ => x ^ (5 - ρ)) (Icc 0 R) :=
    continuousOn_id.rpow_const (fun _ _ => Or.inr (by linarith))
  have hFc : ContinuousOn F (Icc 0 R) :=
    ((((continuousOn_const.mul hgc).mul hpow5).mul (hXc.pow 4)).div_const 4)
  have hAc : ContinuousOn A (Icc 0 R) :=
    (((continuousOn_const.mul hgc).mul hpow4).mul (hXc.pow 3)).mul
      ((continuousOn_const.mul hXc).add (continuousOn_id.mul hXr))
  have hBc : ContinuousOn B (Icc 0 R) :=
    ((((continuousOn_const.mul hgc).mul hpow4).mul (hXc.pow 4)).div_const 4)
  have hCc : ContinuousOn C (Icc 0 R) :=
    ((((continuousOn_const.mul hgr).mul hpow5).mul (hXc.pow 4)).div_const 4)
  have hAi := hAc.intervalIntegrable_of_Icc (μ := volume) hR.le
  have hBi := hBc.intervalIntegrable_of_Icc (μ := volume) hR.le
  have hCi := hCc.intervalIntegrable_of_Icc (μ := volume) hR.le
  have hFi : IntervalIntegrable Fp volume 0 R := (hAi.sub (hBi.const_mul _)).add hCi
  have hFd : ∀ x ∈ Ioo 0 R, HasDerivAt F (Fp x) x := by
    intro x hx
    have hXd := (hX x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    have hgd := (hg x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    have hp := (hasDerivAt_id x).rpow_const (p := 5 - ρ) (Or.inl hx.1.ne')
    have hd := ((((hgd.const_mul L).mul hp).mul (hXd.pow 4)).div_const 4)
    have he : x ^ (5 - ρ) = x * x ^ (4 - ρ) := by
      rw [show (5 - ρ : ℝ) = 1 + (4 - ρ) by ring, Real.rpow_add hx.1, Real.rpow_one]
    convert hd using 1
    · rfl
    · simp only [Fp, A, B, C, Pi.mul_apply, Pi.pow_apply, id_eq]
      rw [show (5 - ρ - 1 : ℝ) = 4 - ρ by ring, he]
      ring
  have hFTC : (∫ x in 0..R, Fp x) = L * g R * R ^ (5 - ρ) * X R ^ 4 / 4 := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hFc hFd hFi
    simpa only [F, Real.zero_rpow (by linarith : (5 - ρ : ℝ) ≠ 0), mul_zero, zero_mul, zero_div, sub_zero] using he
  have hid : (∫ x in 0..R, A x) = L * g R * R ^ (5 - ρ) * X R ^ 4 / 4 +
      (1 + ρ) * (∫ x in 0..R, B x) - (∫ x in 0..R, C x) := by
    change (∫ x in 0..R, A x - (1 + ρ) * B x + C x) = _ at hFTC
    rw [intervalIntegral.integral_add (hAi.sub (hBi.const_mul _)) hCi,
      intervalIntegral.integral_sub hAi (hBi.const_mul _), intervalIntegral.integral_const_mul] at hFTC
    linarith only [hFTC]
  refine ⟨hid, ?_⟩
  have hCn : 0 ≤ ∫ x in 0..R, C x := intervalIntegral.integral_nonneg hR.le (fun x hx => by
    dsimp only [C]
    have hgn := hgrn x hx
    have hxp := Real.rpow_nonneg hx.1 (5 - ρ)
    positivity)
  linarith only [hid, hCn]

end CriticalCollapse.Mgi284
