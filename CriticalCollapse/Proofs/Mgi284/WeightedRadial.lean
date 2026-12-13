module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set MeasureTheory

/-- Graph node `MG-H1-IMP#weighted-energy`:
a continuous radial factor times r⁻ρ is integrable for ρ<1. -/
theorem weightedRadial_integrable {R ρ : ℝ} {f : ℝ → ℝ} (hR : 0 ≤ R)
    (hρ : ρ < 1) (hf : ContinuousOn f (Icc 0 R)) :
    IntervalIntegrable (fun x => x ^ (-ρ) * f x) volume 0 R := by
  have hw : IntervalIntegrable (fun x : ℝ => x ^ (-ρ)) volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  exact hw.mul_continuousOn (by rwa [uIcc_of_le hR])

/-- Graph node `MG-H1-IMP#weighted-energy`:
the weighted radial Hardy inequality and exact integration by parts, including
integrability at the centre. These are the source densities after ψ=r^(3/2)X.
The derivatives are within the closed radial interval. -/
theorem mgH1Imp_hardyIbp_radial {R ρ : ℝ} {X Xr gb gbr : ℝ → ℝ}
    (hR : 0 < R) (hρ : ρ < 1)
    (hX : ∀ x ∈ Icc 0 R, HasDerivWithinAt X (Xr x) (Icc 0 R) x)
    (hXr : ContinuousOn Xr (Icc 0 R))
    (hg : ∀ x ∈ Icc 0 R, HasDerivWithinAt gb (gbr x) (Icc 0 R) x)
    (hgr : ContinuousOn gbr (Icc 0 R)) (hgn : ∀ x ∈ Icc 0 R, 0 ≤ gb x) :
    let P := fun x => x ^ (-ρ) * (gb x * (3 / 2 * X x + x * Xr x) ^ 2)
    let Q := fun x => x ^ (-ρ) * (gb x * X x ^ 2)
    let Gm := fun x => x ^ (-ρ) * (gbr x * x * X x ^ 2)
    let T := fun x => x ^ (-ρ) * (9 / 8 * gb x * X x ^ 2 + 3 / 4 * gb x * x * X x * Xr x)
    IntervalIntegrable P volume 0 R ∧ IntervalIntegrable Q volume 0 R ∧
    IntervalIntegrable Gm volume 0 R ∧ IntervalIntegrable T volume 0 R ∧
    (gb R * R ^ (1 - ρ) * X R ^ 2 + (1 + ρ) * (∫ x in 0..R, Q x) ≤
      (∫ x in 0..R, P x) + ∫ x in 0..R, Gm x) ∧
    ((∫ x in 0..R, T x) = 3 / 8 * (gb R * R ^ (1 - ρ) * X R ^ 2) +
      (3 * (2 + ρ) * (∫ x in 0..R, Q x) - 3 * (∫ x in 0..R, Gm x)) / 8) := by
  dsimp only
  let P := fun x => x ^ (-ρ) * (gb x * (3 / 2 * X x + x * Xr x) ^ 2)
  let Q := fun x => x ^ (-ρ) * (gb x * X x ^ 2)
  let Gm := fun x => x ^ (-ρ) * (gbr x * x * X x ^ 2)
  let T := fun x => x ^ (-ρ) * (9 / 8 * gb x * X x ^ 2 + 3 / 4 * gb x * x * X x * Xr x)
  let B := fun x => gb x * x ^ (1 - ρ) * X x ^ 2
  let Br := fun x => x ^ (-ρ) *
    (gbr x * x * X x ^ 2 + (1 - ρ) * gb x * X x ^ 2 + 2 * gb x * x * X x * Xr x)
  have hXc : ContinuousOn X (Icc 0 R) := fun x hx => (hX x hx).continuousWithinAt
  have hgc : ContinuousOn gb (Icc 0 R) := fun x hx => (hg x hx).continuousWithinAt
  have hPc : ContinuousOn (fun x => gb x * (3 / 2 * X x + x * Xr x) ^ 2) (Icc 0 R) :=
    hgc.mul (((continuousOn_const.mul hXc).add (continuousOn_id.mul hXr)).pow 2)
  have hQc : ContinuousOn (fun x => gb x * X x ^ 2) (Icc 0 R) := hgc.mul (hXc.pow 2)
  have hGc : ContinuousOn (fun x => gbr x * x * X x ^ 2) (Icc 0 R) :=
    (hgr.mul continuousOn_id).mul (hXc.pow 2)
  have hCc : ContinuousOn (fun x => gb x * x * X x * Xr x) (Icc 0 R) :=
    ((hgc.mul continuousOn_id).mul hXc).mul hXr
  have hPi := weightedRadial_integrable hR.le hρ hPc
  have hQi := weightedRadial_integrable hR.le hρ hQc
  have hGi := weightedRadial_integrable hR.le hρ hGc
  have hTi : IntervalIntegrable T volume 0 R := by
    apply weightedRadial_integrable hR.le hρ
    convert (hQc.const_mul (9 / 8 : ℝ)).add (hCc.const_mul (3 / 4 : ℝ)) using 1
    funext x
    simp only [Pi.add_apply]
    ring
  have hBi : IntervalIntegrable Br volume 0 R := by
    apply weightedRadial_integrable hR.le hρ
    convert (hGc.add (hQc.const_mul (1 - ρ))).add (hCc.const_mul 2) using 1
    funext x
    simp only [Pi.add_apply]
    ring
  have hBc : ContinuousOn B (Icc 0 R) :=
    (hgc.mul (continuousOn_id.rpow_const (fun _ _ => Or.inr (by linarith)))).mul (hXc.pow 2)
  have hBd : ∀ x ∈ Ioo 0 R, HasDerivAt B (Br x) x := by
    intro x hx
    have hxd := (hX x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    have hgd := (hg x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    have hd := (hgd.mul ((hasDerivAt_id x).rpow_const (p := 1 - ρ) (Or.inl hx.1.ne'))).mul (hxd.pow 2)
    have hp : x ^ (1 - ρ) = x * x ^ (-ρ) := by
      rw [sub_eq_add_neg, Real.rpow_add hx.1, Real.rpow_one]
    convert hd using 1
    · rfl
    · simp only [Br, Pi.mul_apply, Pi.pow_apply, id_eq]
      rw [show (1 - ρ - 1 : ℝ) = -ρ by ring, hp]
      ring
  have hFTC : (∫ x in 0..R, Br x) = gb R * R ^ (1 - ρ) * X R ^ 2 := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hBc hBd hBi
    simpa only [B, Real.zero_rpow (by linarith : (1 - ρ : ℝ) ≠ 0), mul_zero, zero_mul, sub_zero] using he
  have hHardy : gb R * R ^ (1 - ρ) * X R ^ 2 + (1 + ρ) * (∫ x in 0..R, Q x) ≤
      (∫ x in 0..R, P x) + ∫ x in 0..R, Gm x := by
    have he := intervalIntegral.integral_mono_on hR.le hBi ((hPi.sub (hQi.const_mul (1 + ρ))).add hGi)
      (fun x hx => by
        dsimp only [Br, P, Q, Gm]
        nlinarith only [mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.1 (-ρ)) (hgn x hx))
          (sq_nonneg (1 / 2 * X x + x * Xr x))])
    rw [intervalIntegral.integral_add (hPi.sub (hQi.const_mul (1 + ρ))) hGi,
      intervalIntegral.integral_sub hPi (hQi.const_mul (1 + ρ)),
      intervalIntegral.integral_const_mul, hFTC] at he
    linarith
  have hTid : T = fun x => 3 / 8 * Br x + (3 * (2 + ρ) / 8) * Q x - 3 / 8 * Gm x := by
    funext x; dsimp only [T, Br, Q, Gm]; ring
  refine ⟨hPi, hQi, hGi, hTi, hHardy, ?_⟩
  change (∫ x in 0..R, T x) = 3 / 8 * (gb R * R ^ (1 - ρ) * X R ^ 2) +
    (3 * (2 + ρ) * (∫ x in 0..R, Q x) - 3 * (∫ x in 0..R, Gm x)) / 8
  rw [hTid, intervalIntegral.integral_sub ((hBi.const_mul _).add (hQi.const_mul _)) (hGi.const_mul _),
    intervalIntegral.integral_add (hBi.const_mul _) (hQi.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hFTC]
  ring

end CriticalCollapse.Mgi284
