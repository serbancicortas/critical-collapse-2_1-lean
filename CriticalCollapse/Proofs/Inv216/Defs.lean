module

public import CriticalCollapse.Proofs.Inv216.Bridge

/-!
# GT-CT-MAIN#invariance: source-defined constants

Constants of the node `GT-CT-MAIN#invariance`.  Each is a named source expression; nothing here
bundles a conclusion.
-/

@[expose] public section
namespace CriticalCollapse.Inv216
open Set YClass ReadyD179

/-- `C_A2 := 4 + C_a + C_𝔐` of GT-CT-AB2 (node NOTE "C_A2, not
CTX C_A"). -/
noncomputable def cA2 (α : ℝ) : ℝ := 4 + Flat.gtCtAb2Ca α + Flat.gtCtAb2CM α

/-- `K := 9 C_A2 M̂ + 1 C_Y := 9` fixed at level 1). -/
noncomputable def ballRadius (α Mhat : ℝ) : ℝ := 9 * cA2 α * Mhat + 1

/-- `C_SN2(κ₂,η₂) := 336 L₂³ + 216 𝔩₂²(𝔩₂ + 3 Z₂*)` ("Moreover" line of
C3X-H2 consequences), with the landed `L₂ = bigL2`, `𝔩₂ = smallL2`,
`Z₂* = z2Star`. -/
noncomputable def cSN2 (Λ α κ η : ℝ) : ℝ :=
  336 * bigL2 Λ κ ^ 3 + 216 * smallL2 Λ κ ^ 2 * (smallL2 Λ κ + 3 * z2Star Λ α κ η)

/-- `δ₃(M̂) := min{1, 1/𝐌_K, [C_A2(𝐌_K M̂ + 4 C_SN2(K))]^{-1/(1-β)}}`, `β = α - 1/2`, with
`K = 9 C_A2 M̂ + 1`, `𝐌_K = 4(1+|Λ|+K²)` and `C_SN2(K) = C_SN2(K,K)`. -/
noncomputable def delta3 (Λ α Mhat : ℝ) : ℝ :=
  min 1 (min (1 / bigM2 Λ (ballRadius α Mhat))
    ((cA2 α * (bigM2 Λ (ballRadius α Mhat) * Mhat +
        4 * cSN2 Λ α (ballRadius α Mhat) (ballRadius α Mhat))) ^
      (-(1 / (1 - (α - 1 / 2))))))

theorem ab2Ca_nonneg {α : ℝ} (hα : 1 / 2 < α) : 0 ≤ Flat.gtCtAb2Ca α := by
  unfold Flat.gtCtAb2Ca
  have hb : 0 < α - 1 / 2 := by linarith
  have := yc1_nonneg hα
  have := one_le_yc2 (α := α)
  positivity

theorem ab2CM_nonneg {α : ℝ} (hα : 1 / 2 < α) : 0 ≤ Flat.gtCtAb2CM α := by
  unfold Flat.gtCtAb2CM
  have hb : 0 < α - 1 / 2 := by linarith
  have := ab2Ca_nonneg hα
  have := one_le_yc2 (α := α)
  positivity

theorem cA2_ge_four {α : ℝ} (hα : 1 / 2 < α) : 4 ≤ cA2 α := by
  unfold cA2
  linarith [ab2Ca_nonneg hα, ab2CM_nonneg hα]

theorem ballRadius_ge_one {α Mhat : ℝ} (hα : 1 / 2 < α) (hM : 0 ≤ Mhat) : 1 ≤ ballRadius α Mhat := by
  unfold ballRadius
  have := cA2_ge_four hα
  nlinarith

end CriticalCollapse.Inv216
