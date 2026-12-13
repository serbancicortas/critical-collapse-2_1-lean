module

public import Mathlib
public import CriticalCollapse.Proofs.Loc4b.D1Main

/-!
# GT-CT-D1, second-order bound (`k ≥ 1`): `‖∂²D‖ ≤ sup|H| + ρ‖H‖_{C¹}`
 

From `∂_ρD = ½(P₊ + P₋)`, `∂_tD = ½(P₊ − P₋)`, `∂_ρP_c = ρ Y_c + X_c` and `∂_tP_c = ρ ∫₀¹ ∂_τH`,
where `X_c = ∫₀¹ H(char)`, `Y_c = ∫₀¹ (s ∂_σH + c(1−s) ∂_τH)(char)`.
-/

@[expose] public section

namespace CriticalCollapse
namespace Loc4b

open Set Loc4 Abel intervalIntegral

variable {D : Set (ℝ × ℝ)}

/-- `|Y_c| ≤ M₁`. -/
theorem abs_Yc_le {c : ℝ} (hc : |c| ≤ 1) (hstar : CharStar c D) {U V : ℝ × ℝ → ℝ}
    (hU : ContinuousOn U D) (hV : ContinuousOn V D) {M₁ : ℝ}
    (hUM : ∀ z ∈ D, |U z| ≤ M₁) (hVM : ∀ z ∈ D, |V z| ≤ M₁) {p : ℝ × ℝ} (hp : p ∈ D) :
    |chI c 1 1 0 U p + chI c (1 * c) 0 1 V p| ≤ M₁ := by
  rw [chI, chI, ← integral_add (intChI hstar 1 1 0 hU hp) (intChI hstar (1 * c) 0 1 hV hp)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := M₁)
    (f := fun s => chW 1 1 0 s * U (charMap c s p) + chW (1 * c) 0 1 s * V (charMap c s p))
    fun s hs => by
      have hs' := mem_Icc_of_mem_uIoc hs
      have h1 := hUM _ (hstar p hp s hs')
      have h2 := hVM _ (hstar p hp s hs')
      have hs1 : 0 ≤ 1 - s := by linarith [hs'.2]
      simp only [chW, pow_one, pow_zero, mul_one, one_mul, Real.norm_eq_abs]
      calc |s * U (charMap c s p) + c * (1 - s) * V (charMap c s p)|
          ≤ |s * U (charMap c s p)| + |c * (1 - s) * V (charMap c s p)| := abs_add_le _ _
        _ = s * |U (charMap c s p)| + |c| * (1 - s) * |V (charMap c s p)| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hs'.1, abs_of_nonneg hs1]
        _ ≤ s * M₁ + 1 * (1 - s) * M₁ := by
            have := hs'.1
            gcongr
        _ = M₁ := by ring
  simpa using this

/-- Graph node GT-CT-D1 ( clause `k ≥ 1`), second-order
bound: on `Δ_J = sideTriangle t₀ δ` (`0 < δ`), for `H ∈ C^k(Δ_J)`, `k = n+1 ≥ 1`, with
`|H| ≤ M₀` and `|∂_ρH|, |∂_tH| ≤ M₁` on `Δ_J`, every second derivative of `D = D[H]`
(`∂_ρ∂_ρ`, `∂_t∂_ρ`, `∂_ρ∂_t`, `∂_t∂_t`, within `Δ_J`) is bounded at `(ρ,t)` by `M₀ + ρ M₁`
(`‖∂²D‖ ≤ sup|H| + ρ‖H‖_{C¹}`). -/
theorem gtCtD1_secondOrderBound (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) {H : ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ (n + 1 : ℕ) H (sideTriangle t₀ δ)) {M₀ M₁ : ℝ}
    (hM₀ : ∀ q ∈ sideTriangle t₀ δ, |H q| ≤ M₀)
    (hM₁ : ∀ q ∈ sideTriangle t₀ δ, |partialU (sideTriangle t₀ δ) H q| ≤ M₁ ∧
      |partialV (sideTriangle t₀ δ) H q| ≤ M₁)
    {p : ℝ × ℝ} (hp : p ∈ sideTriangle t₀ δ) :
    |partialU (sideTriangle t₀ δ) (partialU (sideTriangle t₀ δ) (sideD H)) p| ≤ M₀ + p.1 * M₁ ∧
    |partialV (sideTriangle t₀ δ) (partialU (sideTriangle t₀ δ) (sideD H)) p| ≤ M₀ + p.1 * M₁ ∧
    |partialU (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) (sideD H)) p| ≤ M₀ + p.1 * M₁ ∧
    |partialV (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) (sideD H)) p| ≤ M₀ + p.1 * M₁ := by
  set Δ := sideTriangle t₀ δ with hΔ
  have hDD := d1Dom_sideTriangle t₀ hδ
  have hs := hDD.udiff
  have hH1 : ContDiffOn ℝ 1 H Δ := hH.of_le (by exact_mod_cast Nat.le_add_left 1 n)
  have hρ : 0 ≤ p.1 := hp.1
  have hM₀0 : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ p hp)
  have hM₁0 : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ p hp).1
  have hg'c : ContinuousOn (fderivWithin ℝ H Δ) Δ := hH1.continuousOn_fderivWithin hs le_rfl
  have hUc : ContinuousOn (partialU Δ H) Δ := fun z hz =>
    (hg'c z hz).clm_apply continuousWithinAt_const
  have hVc : ContinuousOn (partialV Δ H) Δ := fun z hz =>
    (hg'c z hz).clm_apply continuousWithinAt_const
  have heq : EqOn (sideD H) (solW H) Δ := fun q hq => sideD_eq_solW hH.continuousOn hq
  have hU : EqOn (partialU Δ (sideD H)) (fun q => 1 / 2 * charF H q) Δ :=
    fun q hq => (partialU_congr heq hq).trans (partialU_solW hDD hH1 hq)
  have hV : EqOn (partialV Δ (sideD H)) (fun q => 1 / 2 * charG H q) Δ :=
    fun q hq => (partialV_congr heq hq).trans (partialV_solW hDD hH1 hq)
  have dF : DifferentiableOn ℝ (charF H) Δ :=
    (contDiffOn_charF hDD 1 hH1).differentiableOn one_ne_zero
  have dG : DifferentiableOn ℝ (charG H) Δ :=
    (contDiffOn_charG hDD 1 hH1).differentiableOn one_ne_zero
  -- bounds on the derivatives of `P_c`
  have hUP : ∀ {c : ℝ}, |c| ≤ 1 → CharStar c Δ → |partialU Δ (charP c H) p| ≤ M₀ + p.1 * M₁ := by
    intro c hc hstar
    rw [partialU_charP hDD.compact hDD.convex hc hstar hs hH1 hp]
    have h1 := abs_Yc_le hc hstar hUc hVc (fun z hz => (hM₁ z hz).1) (fun z hz => (hM₁ z hz).2) hp
    have h2 := abs_chI_le hstar 1 0 0 hM₀ hp
    rw [abs_one, one_mul] at h2
    calc _ ≤ |p.1 * (chI c 1 1 0 (partialU Δ H) p + chI c (1 * c) 0 1 (partialV Δ H) p)| +
          |chI c 1 0 0 H p| := abs_add_le _ _
      _ ≤ p.1 * M₁ + M₀ := by
          rw [abs_mul, abs_of_nonneg hρ]
          exact add_le_add (mul_le_mul_of_nonneg_left h1 hρ) h2
      _ = _ := by ring
  have hVP : ∀ {c : ℝ}, |c| ≤ 1 → CharStar c Δ → |partialV Δ (charP c H) p| ≤ p.1 * M₁ := by
    intro c hc hstar
    rw [partialV_charP hDD.compact hDD.convex hc hstar hs hH1 hp, abs_mul, abs_of_nonneg hρ]
    have h2 := abs_chI_le hstar 1 0 0 (fun z hz => (hM₁ z hz).2) hp
    rw [abs_one, one_mul] at h2
    exact mul_le_mul_of_nonneg_left h2 hρ
  have u1 := hUP abs_one_le hDD.cplus
  have u2 := hUP abs_neg_one_le hDD.cminus
  have v1 := hVP abs_one_le hDD.cplus
  have v2 := hVP abs_neg_one_le hDD.cminus
  have hρM : 0 ≤ p.1 * M₁ := mul_nonneg hρ hM₁0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [partialU_congr hU hp, partialU_const_mul hs dF _ hp]
    dsimp only
    rw [partialU_charF hDD hH1 hp, abs_mul]
    have := abs_add_le (partialU Δ (charP 1 H) p) (partialU Δ (charP (-1) H) p)
    norm_num; linarith
  · rw [partialV_congr hU hp, partialV_const_mul hs dF _ hp]
    dsimp only
    rw [partialV_charF hDD hH1 hp, abs_mul]
    have := abs_add_le (partialV Δ (charP 1 H) p) (partialV Δ (charP (-1) H) p)
    norm_num; linarith
  · rw [partialU_congr hV hp, partialU_const_mul hs dG _ hp]
    dsimp only
    rw [partialU_charG hDD hH1 hp, abs_mul]
    have := abs_sub (partialU Δ (charP 1 H) p) (partialU Δ (charP (-1) H) p)
    norm_num; linarith
  · rw [partialV_congr hV hp, partialV_const_mul hs dG _ hp]
    dsimp only
    rw [partialV_charG hDD hH1 hp, abs_mul]
    have := abs_sub (partialV Δ (charP 1 H) p) (partialV Δ (charP (-1) H) p)
    norm_num; linarith

end Loc4b
end CriticalCollapse

namespace CriticalCollapse
namespace Loc4b

open Set Loc4 Abel intervalIntegral

/-- Graph node GT-CT-D1 ( clause `k ≥ 2`), Γ identity:
on `Δ_J = sideTriangle t₀ δ` (`0 < δ`), for `H ∈ C^k(Δ_J)`, `k = n+2 ≥ 2`,
`∂_ρ³D[H](0,t) = ∂_ρH(0,t)` at every `(0,t) ∈ Δ_J` (within-`Δ_J` partials). -/
theorem gtCtD1_gammaThird (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) {H : ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ (n + 2 : ℕ) H (sideTriangle t₀ δ)) {t : ℝ}
    (ht : ((0 : ℝ), t) ∈ sideTriangle t₀ δ) :
    partialU (sideTriangle t₀ δ) (partialU (sideTriangle t₀ δ)
      (partialU (sideTriangle t₀ δ) (sideD H))) (0, t) =
      partialU (sideTriangle t₀ δ) H (0, t) := by
  set Δ := sideTriangle t₀ δ with hΔ
  have hDD := d1Dom_sideTriangle t₀ hδ
  have hs := hDD.udiff
  have hH1 : ContDiffOn ℝ 1 H Δ := hH.of_le (by exact_mod_cast (by omega : 1 ≤ n + 2))
  have hH2 : ContDiffOn ℝ (1 + 1 : ℕ) H Δ := hH.of_le (by exact_mod_cast (by omega : 1 + 1 ≤ n + 2))
  have hV1 : ContDiffOn ℝ 1 (partialV Δ H) Δ := by
    have := contDiffOn_dirD (e := (0, 1)) (n := 1) hs hH2
    exact this
  have heq : EqOn (sideD H) (solW H) Δ := fun q hq => sideD_eq_solW hH1.continuousOn hq
  have hU : EqOn (partialU Δ (sideD H)) (fun q => 1 / 2 * charF H q) Δ :=
    fun q hq => (partialU_congr heq hq).trans (partialU_solW hDD hH1 hq)
  have dF : DifferentiableOn ℝ (charF H) Δ :=
    (contDiffOn_charF hDD 1 hH1).differentiableOn one_ne_zero
  set Z : ℝ × ℝ → ℝ := fun q => chI 1 1 0 0 (partialV Δ H) q - chI (-1) 1 0 0 (partialV Δ H) q
    with hZ
  set Φ : ℝ × ℝ → ℝ := fun q => H q + 1 / 2 * (q.1 * Z q) with hΦ
  have hEq : EqOn (partialU Δ (partialU Δ (sideD H))) Φ Δ := by
    intro q hq
    rw [partialU_congr hU hq, partialU_const_mul hs dF _ hq]
    dsimp only
    rw [partialU_charF hDD hH1 hq]
    have h1 := transport_plus hDD hH1 hq
    have h2 := transport_minus hDD hH1 hq
    rw [partialV_charP hDD.compact hDD.convex abs_one_le hDD.cplus hs hH1 hq] at h1
    rw [partialV_charP hDD.compact hDD.convex abs_neg_one_le hDD.cminus hs hH1 hq] at h2
    simp only [hΦ, hZ]
    linarith
  have hHd : HasFDerivWithinAt H (fderivWithin ℝ H Δ (0, t)) Δ (0, t) :=
    ((hH1.differentiableOn one_ne_zero) _ ht).hasFDerivWithinAt
  have hZd := (hasFDerivWithinAt_chI hDD.compact hDD.convex abs_one_le hDD.cplus hs 1 0 0 hV1 ht).sub
    (hasFDerivWithinAt_chI hDD.compact hDD.convex abs_neg_one_le hDD.cminus hs 1 0 0 hV1 ht)
  have hfst : HasFDerivWithinAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) Δ (0, t) :=
    hasFDerivWithinAt_fst
  have hΦd' := hHd.add ((hfst.mul hZd).const_mul (1 / 2))
  have hΦd : HasFDerivWithinAt Φ _ Δ (0, t) := hΦd'
  rw [partialU_congr hEq ht, partialU, hΦd.fderivWithin (hs _ ht)]
  simp [chI_one_zero]
  rfl

end Loc4b
end CriticalCollapse
