module

public import CriticalCollapse.Proofs.Riixi300.RiiXi
public import CriticalCollapse.Proofs.Riid288.Main

@[expose] public section
namespace CriticalCollapse.RrChainC

open Set Riid288 Riixi300

/-- RR-64-B1, RR64B-CLOSE §3.1. The actual normalized scalar flux
controls the outgoing approximate trace on the closed clipped curve.
The cutoff depends on the lower dispersion exponent and the fixed
flux constant, before the curve endpoints or perturbation. -/
theorem rr64b1_clippedThetaBound {C β₀ : ℝ} (hC : 0 < C) (hβ₀ : 0 < β₀) :
    ∃ U > 0, ∀ {d Λ uIn t β : ℝ},
      d ≠ 0 → d^2 ≤ 1 → Λ < 0 → -U ≤ uIn → uIn ≤ t → t < 0 → β₀ ≤ β →
      ∀ (ν Θ : ℝ → ℝ),
        (∀ u ∈ Icc uIn t,
          let v := vCurve d Λ u
          (1/4 ≤ ν v) ∧ abs ((Θ v)^2 * ν v - d^2 / |v|) ≤ C*(|u|^β*|v|^(-1:ℝ))) →
        ∀ v ∈ Icc (vCurve d Λ uIn) (vCurve d Λ t),
          |Θ v| ≤ 3*|v|^(-(1/2):ℝ) := by
  let k := min 1 C⁻¹
  let U := k^(β₀⁻¹)
  have hk : 0 < k := lt_min one_pos (inv_pos.mpr hC)
  have hU : 0 < U := Real.rpow_pos_of_pos hk _
  have hU1 : U ≤ 1 := Real.rpow_le_one hk.le (min_le_left _ _) (inv_nonneg.mpr hβ₀.le)
  refine ⟨U,hU,?_⟩
  intro d Λ uIn t β hd hd₁ hΛ huIn hIn ht hβ ν Θ hRows v hv
  have hv₀ := hv.2.trans_lt (xi_vCurve_neg_of_neg hd hΛ ht)
  let u := uCurve d Λ v
  have hlo : uIn ≤ u := (xi_vCurve_le_iff_le_uCurve hd hΛ (hIn.trans_lt ht) hv₀).mp hv.1
  have hhi : u ≤ t := by
    by_contra! h
    have hrev := (xi_vCurve_le_iff_le_uCurve hd hΛ ht hv₀).mpr h.le
    have heq := congrArg (uCurve d Λ) (hv.2.antisymm hrev)
    rw [uCurve_vCurve (sq_pos_of_ne_zero hd) hΛ ht] at heq
    exact h.ne heq.symm
  have hu₀ := hhi.trans_lt ht
  have hAbs : |u| ≤ U := by
    rw [abs_of_neg hu₀]
    exact neg_le.mp (huIn.trans hlo)
  have hPow : |u|^β ≤ C⁻¹ := calc
    _ ≤ |u|^β₀ := Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hu₀.ne)
      (hAbs.trans hU1) hβ
    _ ≤ U^β₀ := Real.rpow_le_rpow (abs_nonneg _) hAbs hβ₀.le
    _ = k := by dsimp only [U]; rw [← Real.rpow_mul hk.le,inv_mul_cancel₀ hβ₀.ne',Real.rpow_one]
    _ ≤ _ := min_le_right _ _
  obtain ⟨hν,herr⟩ := hRows u ⟨hlo,hhi⟩
  have hvu : vCurve d Λ u = v := vCurve_uCurve (sq_pos_of_ne_zero hd) hΛ hv₀
  rw [hvu] at hν
  rw [hvu,Real.rpow_neg_one] at herr
  have hInv : 0 ≤ |v|⁻¹ := inv_nonneg.mpr (abs_nonneg _)
  have hCpow : C*|u|^β ≤ 1 :=
    (mul_le_mul_of_nonneg_left hPow hC.le).trans_eq (mul_inv_cancel₀ hC.ne')
  have hRhs : C*(|u|^β*|v|⁻¹) ≤ |v|⁻¹ := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hInv hCpow
  have hBase : d^2/|v| ≤ |v|⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left hInv hd₁
  have hΘ : (Θ v)^2 ≤ 8*|v|⁻¹ := by
    nlinarith only [(abs_le.mp herr).2,hRhs,hBase,
      mul_le_mul_of_nonneg_right hν (sq_nonneg (Θ v))]
  have hvPow : (|v|^(-(1/2):ℝ))^2 = |v|⁻¹ := by
    rw [← Real.rpow_mul_natCast (abs_nonneg _) _ 2]
    convert Real.rpow_neg_one (|v|) using 1
    norm_num
  apply (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ 3*|v|^(-(1/2):ℝ) by positivity)).mp
  rw [sq_abs,mul_pow,hvPow]
  nlinarith only [hΘ,hInv]

end CriticalCollapse.RrChainC
