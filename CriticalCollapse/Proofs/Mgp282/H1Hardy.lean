module

public import CriticalCollapse.Proofs.Mgp282.H1Algebra

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set MeasureTheory

/-- Graph node MG-H1#hardy-ibp, Steps 2–3 (MASS-GAP L388–398): the
radial Hardy inequality, exact integration by parts, and one-eighth
coercivity. P,Q,Gm,T are the continuous source density extensions after
ψ=r^(3/2)X is substituted; derivatives are within the closed radial interval.
The model slice identification is separate from this complete radial calculus lemma. -/
lemma mgH1HardyIbp_radial {R : ℝ} {X Xr gb gbr : ℝ → ℝ} (hR : 0 < R)
    (hX : ∀ x ∈ Icc 0 R, HasDerivWithinAt X (Xr x) (Icc 0 R) x)
    (hXr : ContinuousOn Xr (Icc 0 R))
    (hg : ∀ x ∈ Icc 0 R, HasDerivWithinAt gb (gbr x) (Icc 0 R) x)
    (hgr : ContinuousOn gbr (Icc 0 R)) (hgn : ∀ x ∈ Icc 0 R, 0 ≤ gb x) :
    let P := fun x => gb x * (3 / 2 * X x + x * Xr x) ^ 2
    let Q := fun x => gb x * X x ^ 2
    let Gm := fun x => gbr x * x * X x ^ 2
    let T := fun x => 9 / 8 * gb x * X x ^ 2 + 3 / 4 * gb x * x * X x * Xr x
    (gb R * R * X R ^ 2 + (∫ x in 0..R, Q x) ≤
      (∫ x in 0..R, P x) + ∫ x in 0..R, Gm x) ∧
    ((∫ x in 0..R, T x) = 3 / 8 * (gb R * R * X R ^ 2) +
      (6 * (∫ x in 0..R, Q x) - 3 * (∫ x in 0..R, Gm x)) / 8) ∧
    ((∫ x in 0..R, P x) - (∫ x in 0..R, T x) ≥
      ((∫ x in 0..R, P x) + (∫ x in 0..R, Q x)) / 8 - (∫ x in 0..R, Gm x) / 2) := by
  dsimp only
  let P := fun x => gb x * (3 / 2 * X x + x * Xr x) ^ 2
  let Q := fun x => gb x * X x ^ 2
  let Gm := fun x => gbr x * x * X x ^ 2
  let T := fun x => 9 / 8 * gb x * X x ^ 2 + 3 / 4 * gb x * x * X x * Xr x
  let B := fun x => gb x * x * X x ^ 2
  let Br := fun x => gbr x * x * X x ^ 2 + gb x * X x ^ 2 + 2 * gb x * x * X x * Xr x
  have hXc : ContinuousOn X (Icc 0 R) := fun x hx => (hX x hx).continuousWithinAt
  have hgc : ContinuousOn gb (Icc 0 R) := fun x hx => (hg x hx).continuousWithinAt
  have hPc : ContinuousOn P (Icc 0 R) := hgc.mul
    (((continuousOn_const.mul hXc).add (continuousOn_id.mul hXr)).pow 2)
  have hQc : ContinuousOn Q (Icc 0 R) := hgc.mul (hXc.pow 2)
  have hGmc : ContinuousOn Gm (Icc 0 R) := (hgr.mul continuousOn_id).mul (hXc.pow 2)
  have hBrc : ContinuousOn Br (Icc 0 R) :=
    ((hGmc.add hQc).add ((((continuousOn_const.mul hgc).mul continuousOn_id).mul hXc).mul hXr))
  have hPi := hPc.intervalIntegrable_of_Icc (μ := volume) hR.le
  have hQi := hQc.intervalIntegrable_of_Icc (μ := volume) hR.le
  have hGi := hGmc.intervalIntegrable_of_Icc (μ := volume) hR.le
  have hBi := hBrc.intervalIntegrable_of_Icc (μ := volume) hR.le
  have hBd : ∀ x ∈ Icc 0 R, HasDerivWithinAt B (Br x) (Icc 0 R) x := by
    intro x hx
    have hd := ((hg x hx).mul (hasDerivWithinAt_id x (Icc 0 R))).mul ((hX x hx).pow 2)
    simp only [Pi.pow_apply, Pi.mul_apply, id_eq] at hd
    convert! hd using 1
    dsimp only [B, Br]
    ring
  have hFTC : (∫ x in 0..R, Br x) = gb R * R * X R ^ 2 := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := B) (f' := Br) hR.le
      ((hgc.mul continuousOn_id).mul (hXc.pow 2))
      (fun x hx => (hBd x ⟨hx.1.le,hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)) hBi
    simpa only [B, mul_zero, zero_mul, sub_zero] using he
  have hHardy : gb R * R * X R ^ 2 + (∫ x in 0..R, Q x) ≤
      (∫ x in 0..R, P x) + ∫ x in 0..R, Gm x := by
    have he := intervalIntegral.integral_mono_on hR.le hBi ((hPi.sub hQi).add hGi)
      (fun x hx => by
        dsimp only [Br, P, Q, Gm]
        nlinarith only [mul_nonneg (hgn x hx) (sq_nonneg (1 / 2 * X x + x * Xr x))])
    rw [intervalIntegral.integral_add (hPi.sub hQi) hGi,
      intervalIntegral.integral_sub hPi hQi, hFTC] at he
    linarith
  have hTidentity : T = fun x => 3 / 8 * Br x + 3 / 4 * Q x - 3 / 8 * Gm x := by
    funext x
    dsimp only [T, Br, Q, Gm]
    ring
  have hIbp : (∫ x in 0..R, T x) = 3 / 8 * (gb R * R * X R ^ 2) +
      (6 * (∫ x in 0..R, Q x) - 3 * (∫ x in 0..R, Gm x)) / 8 := by
    rw [hTidentity,
      intervalIntegral.integral_sub ((hBi.const_mul _).add (hQi.const_mul _)) (hGi.const_mul _),
      intervalIntegral.integral_add (hBi.const_mul _) (hQi.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hFTC]
    ring
  refine ⟨hHardy, hIbp, ?_⟩
  have hIbp' : (∫ x in 0..R, T x) = 3 * (gb R * R * X R ^ 2) / 8 +
      (6 * (∫ x in 0..R, Q x) - 3 * (∫ x in 0..R, Gm x)) / 8 := by linarith only [hIbp]
  have hc := (mgH1HardyIbp_coercivity (S := 0) (T := ∫ x in 0..R, T x)
    (mul_nonneg (mul_nonneg (hgn R ⟨hR.le,le_rfl⟩) hR.le) (sq_nonneg _)) hHardy hIbp').2
  change (∫ x in 0..R, P x) - (∫ x in 0..R, T x) ≥
    ((∫ x in 0..R, P x) + (∫ x in 0..R, Q x)) / 8 - (∫ x in 0..R, Gm x) / 2
  linarith only [hc]


end CriticalCollapse.Mgp282
