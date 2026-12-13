module

public import CriticalCollapse.Proofs.Abel.SidewaysS2
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# GT-CT-D1 (partial): the sideways d'Alembert operator `D`

Source: L.311–317. Only the order-0 bound
`|D[H]| ≤ ½ρ²‖H‖` and the initial data `D = D_ρ = 0` at `ρ = 0` are formalised here. See `DAlembertGap.lean` for the obstruction to
interpreting the full `k = 0` clause classically.
-/

@[expose] public section

namespace CriticalCollapse.Abel

open Real Set MeasureTheory intervalIntegral Filter Topology

/-- `D[H](ρ,t) := ½∫₀^ρ ∫_{|t−τ|<ρ−σ} H(σ,τ) dτ dσ`, the inner
integral written as `∫_{t−(ρ−σ)}^{t+(ρ−σ)}`. -/
noncomputable def sideD (H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2) * ∫ σ in (0 : ℝ)..p.1, ∫ τ in (p.2 - (p.1 - σ))..(p.2 + (p.1 - σ)), H (σ, τ)

/-- Graph node GT-CT-D1, order-0 clause only: for `H` bounded by
`M` on `Δ_J` (in particular `H ∈ C⁰(Δ_J)`, `M = ‖H‖`), `|D[H](ρ,t)| ≤ ½ρ²M` on `Δ_J`. -/
theorem gtCtD1_order0 {t₀ δ M : ℝ} {H : ℝ × ℝ → ℝ}
    (hM : ∀ q ∈ sideTriangle t₀ δ, |H q| ≤ M) {p : ℝ × ℝ} (hp : p ∈ sideTriangle t₀ δ) :
    |sideD H p| ≤ (1 / 2) * p.1 ^ 2 * M := by
  obtain ⟨ρ, t⟩ := p
  have hρ : 0 ≤ ρ := hp.1
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM _ hp)
  have hinner : ∀ σ ∈ Ioc 0 ρ, ‖∫ τ in (t - (ρ - σ))..(t + (ρ - σ)), H (σ, τ)‖ ≤
      2 * M * (ρ - σ) := by
    intro σ hσ
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := t - (ρ - σ)) (b := t + (ρ - σ)) (C := M) (f := fun τ => H (σ, τ)) (fun τ hτ => by
        rw [uIoc_of_le (by linarith [hσ.2])] at hτ
        have hmem := sideTriangle_cone (s := t - τ) hp ⟨hσ.1.le, hσ.2⟩
          (abs_le.2 ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
        rw [sub_sub_cancel] at hmem
        rw [Real.norm_eq_abs]; exact hM _ hmem)
    rw [show t + (ρ - σ) - (t - (ρ - σ)) = 2 * (ρ - σ) by ring,
      abs_of_nonneg (show (0 : ℝ) ≤ 2 * (ρ - σ) by linarith [hσ.2])] at hb
    linarith
  have hout := intervalIntegral.norm_integral_le_of_norm_le hρ
    (Eventually.of_forall fun σ hσ => hinner σ hσ)
    ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable
      (μ := volume) 0 ρ)
  have hval : ∫ σ in (0 : ℝ)..ρ, 2 * M * (ρ - σ) = M * ρ ^ 2 := by
    have h := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x) (a := 0) (b := ρ) ρ
    simp only [sub_self, sub_zero] at h
    rw [intervalIntegral.integral_const_mul, h, integral_id]
    ring
  rw [hval] at hout
  simp only [sideD]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [← Real.norm_eq_abs]
  calc 1 / 2 * ‖∫ σ in (0 : ℝ)..ρ, ∫ τ in (t - (ρ - σ))..(t + (ρ - σ)), H (σ, τ)‖
      ≤ 1 / 2 * (M * ρ ^ 2) := by gcongr
    _ = 1 / 2 * ρ ^ 2 * M := by ring

/-- Graph node GT-CT-D1, initial-data clause `D = D_ρ = 0 at ρ = 0`,
for `H` bounded by `M` on `Δ_J` (in particular `H ∈ C⁰(Δ_J)`): at every point `(0,t)` of `Γ ∩ Δ_J`,
`D[H](0,t) = 0` and the `ρ`-derivative of `D[H]` (within `Δ_J`) is `0`. -/
theorem gtCtD1_initialData {t₀ δ M : ℝ} {H : ℝ × ℝ → ℝ}
    (hM : ∀ q ∈ sideTriangle t₀ δ, |H q| ≤ M) {t : ℝ} (_ht : ((0 : ℝ), t) ∈ sideTriangle t₀ δ) :
    sideD H (0, t) = 0 ∧
      HasDerivWithinAt (fun r => sideD H (r, t)) 0 {r | (r, t) ∈ sideTriangle t₀ δ} 0 := by
  have h0 : sideD H (0, t) = 0 := by simp [sideD]
  refine ⟨h0, ?_⟩
  rw [hasDerivWithinAt_iff_isLittleO]
  simp only [h0, sub_zero, smul_zero]
  have hO : (fun r => sideD H (r, t)) =O[𝓝[{r | (r, t) ∈ sideTriangle t₀ δ}] 0] fun r => r ^ 2 := by
    refine Asymptotics.IsBigO.of_bound ((1 / 2) * |M|) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hb := gtCtD1_order0 hM hr
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
    calc |sideD H (r, t)| ≤ 1 / 2 * r ^ 2 * M := hb
      _ ≤ 1 / 2 * |M| * r ^ 2 := by nlinarith [le_abs_self M, sq_nonneg r]
  exact hO.trans_isLittleO ((Asymptotics.isLittleO_pow_id (by norm_num)).mono nhdsWithin_le_nhds)

end CriticalCollapse.Abel
