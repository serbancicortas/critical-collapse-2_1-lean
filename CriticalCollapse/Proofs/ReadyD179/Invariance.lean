module

public import CriticalCollapse.Proofs.ReadyD179.Consts

/-!
# C3X-H2, "consequently `{Z₂ ≤ Z₂*}` is Φ-invariant": the arithmetic of L.296-297 and L.318

Given the one-step bound `Z₂(Φ(X)) ≤ C_Aη₂ + δ^{1-β}(400𝔩₂⁵ + 1100𝔩₂⁴Z₂(X))`, the choice
`δ ≤ (2200𝔩₂⁴)^{-1/(1-β)}` makes `1100𝔩₂⁴δ^{1-β} ≤ 1/2`, and then `Z₂(X) ≤ Z₂*` implies
`Z₂(Φ(X)) ≤ Z₂*`.  This is the real-number core; the one-step bound itself is not proved here.
-/

@[expose] public section
namespace CriticalCollapse.ReadyD179

theorem smallL2_pos (Λ κ₂ : ℝ) : 0 < smallL2 Λ κ₂ := by
  unfold smallL2 bigL2 bigM2
  have : 0 ≤ |Λ| := abs_nonneg Λ
  positivity

/-- `δ^{1-β} ≤ 1/(2200 𝔩₂⁴)` for `0 < δ ≤ (2200 𝔩₂⁴)^{-1/(1-β)}`, `β = α - 1/2`, `α < 1`. -/
theorem rpow_deltaH2_le {Λ α κ₂ δ : ℝ} (hα : α < 1) (hδ0 : 0 < δ)
    (hδ : δ ≤ (2200 * smallL2 Λ κ₂ ^ 4) ^ (-(1 / (1 - (α - 1 / 2))))) :
    δ ^ (1 - (α - 1 / 2)) ≤ 1 / (2200 * smallL2 Λ κ₂ ^ 4) := by
  have hl := smallL2_pos Λ κ₂
  have hb : 0 < 1 - (α - 1 / 2) := by linarith
  have hc : 0 < 2200 * smallL2 Λ κ₂ ^ 4 := by positivity
  calc δ ^ (1 - (α - 1 / 2))
      ≤ ((2200 * smallL2 Λ κ₂ ^ 4) ^ (-(1 / (1 - (α - 1 / 2))))) ^ (1 - (α - 1 / 2)) :=
        Real.rpow_le_rpow hδ0.le hδ hb.le
    _ = (2200 * smallL2 Λ κ₂ ^ 4) ^ (-(1 / (1 - (α - 1 / 2))) * (1 - (α - 1 / 2))) :=
        (Real.rpow_mul hc.le _ _).symm
    _ = 1 / (2200 * smallL2 Λ κ₂ ^ 4) := by
        have : -(1 / (1 - (α - 1 / 2))) * (1 - (α - 1 / 2)) = -1 := by
          rw [neg_mul, one_div, inv_mul_cancel₀ hb.ne']
        rw [this, Real.rpow_neg_one, one_div]

/-- C3X-H2 invariance: from the one-step bound to `Z₂(Φ(X)) ≤ Z₂*`
when `Z₂(X) ≤ Z₂*`, for `0 < δ ≤ δ_{H2}`, `κ₂ ≥ 1`, `η₂ ≥ 0`, `1/2 < α < 1`. -/
theorem c3xH2_invariance_arith {Λ α κ₂ η₂ δ Zx Zp : ℝ} (hα : α < 1) (hκ : 1 ≤ κ₂) (hη : 0 ≤ η₂)
    (hδ0 : 0 < δ) (hδ : δ ≤ deltaH2 Λ α κ₂) (hZx0 : 0 ≤ Zx)
    (hZx : Zx ≤ z2Star Λ α κ₂ η₂)
    (hstep : Zp ≤ cA α * η₂ + δ ^ (1 - (α - 1 / 2)) *
      (400 * smallL2 Λ κ₂ ^ 5 + 1100 * smallL2 Λ κ₂ ^ 4 * Zx)) :
    Zp ≤ z2Star Λ α κ₂ η₂ := by
  have hl := smallL2_pos Λ κ₂
  have hδ1 : δ ≤ 1 := hδ.trans (min_le_left _ _)
  have hδ2 : δ ≤ (2200 * smallL2 Λ κ₂ ^ 4) ^ (-(1 / (1 - (α - 1 / 2)))) := by
    unfold deltaH2 at hδ
    exact hδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have he := rpow_deltaH2_le hα hδ0 hδ2
  have hb : 0 < 1 - (α - 1 / 2) := by linarith
  have he1 : δ ^ (1 - (α - 1 / 2)) ≤ 1 := Real.rpow_le_one hδ0.le hδ1 hb.le
  have he0 : 0 ≤ δ ^ (1 - (α - 1 / 2)) := Real.rpow_nonneg hδ0.le _
  have hl4 : 0 < smallL2 Λ κ₂ ^ 4 := by positivity
  have h1100 : δ ^ (1 - (α - 1 / 2)) * (1100 * smallL2 Λ κ₂ ^ 4) ≤ 1 / 2 := by
    calc δ ^ (1 - (α - 1 / 2)) * (1100 * smallL2 Λ κ₂ ^ 4)
        ≤ 1 / (2200 * smallL2 Λ κ₂ ^ 4) * (1100 * smallL2 Λ κ₂ ^ 4) :=
          mul_le_mul_of_nonneg_right he (by positivity)
      _ = 1 / 2 := by field_simp; ring
  have hcA : 0 < cA α := by unfold cA; have : 0 < 1 - α := by linarith
                            positivity
  have hZstar0 : 0 ≤ z2Star Λ α κ₂ η₂ := by
    unfold z2Star; have := hcA; positivity
  have hterm : δ ^ (1 - (α - 1 / 2)) * (1100 * smallL2 Λ κ₂ ^ 4 * Zx) ≤
      (1 / 2) * z2Star Λ α κ₂ η₂ := by
    calc δ ^ (1 - (α - 1 / 2)) * (1100 * smallL2 Λ κ₂ ^ 4 * Zx)
        = (δ ^ (1 - (α - 1 / 2)) * (1100 * smallL2 Λ κ₂ ^ 4)) * Zx := by ring
      _ ≤ (1 / 2) * z2Star Λ α κ₂ η₂ := mul_le_mul h1100 hZx hZx0 (by norm_num)
  have h400 : δ ^ (1 - (α - 1 / 2)) * (400 * smallL2 Λ κ₂ ^ 5) ≤ 400 * smallL2 Λ κ₂ ^ 5 :=
    mul_le_of_le_one_left (by positivity) he1
  have hfin : cA α * η₂ + 400 * smallL2 Λ κ₂ ^ 5 + (1 / 2) * z2Star Λ α κ₂ η₂ ≤
      z2Star Λ α κ₂ η₂ := by
    unfold z2Star
    have h1 : 0 ≤ cA α * η₂ := by positivity
    have h2 : 0 ≤ cA α * η₂ * (72 * κ₂) := by positivity
    nlinarith [sq_nonneg κ₂]
  calc Zp ≤ _ := hstep
    _ = cA α * η₂ + (δ ^ (1 - (α - 1 / 2)) * (400 * smallL2 Λ κ₂ ^ 5) +
        δ ^ (1 - (α - 1 / 2)) * (1100 * smallL2 Λ κ₂ ^ 4 * Zx)) := by ring
    _ ≤ cA α * η₂ + (400 * smallL2 Λ κ₂ ^ 5 + (1 / 2) * z2Star Λ α κ₂ η₂) := by
        gcongr
    _ ≤ _ := by linarith

end CriticalCollapse.ReadyD179
