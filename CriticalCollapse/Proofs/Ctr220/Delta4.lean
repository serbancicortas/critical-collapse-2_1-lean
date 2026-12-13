module

public import CriticalCollapse.Proofs.Ctr220.Defs
public import CriticalCollapse.Proofs.GAb1.Main

/-!
# GT-CT-MAIN#contraction: the threshold `δ₄(M̂)`

: "`δ₄` the largest `δ ≤ 1` satisfying
`C_{𝒜1}(1344 M 𝔨_K⁴ δ + 2 C_{X1} δ^{1-β}) ≤ ½`".
-/

@[expose] public section
namespace CriticalCollapse.Ctr220
open Set GAb1 ReadyD179

/-- The contraction factor `C_{𝒜1}(1344 M̂ 𝔨_K⁴ δ + 2 C_{X1} δ^{1-β})`
(node `GT-CT-MAIN#contraction`, SOURCE_CONCLUSION). -/
noncomputable def contractionFactor (Λ α Mhat δ : ℝ) : ℝ :=
  ctxAb1CA α * (1344 * Mhat * kK Λ α Mhat ^ 4 * δ +
    2 * cX1 Λ α Mhat * δ ^ (1 - (α - 1 / 2)))

/-- `δ₄(M̂)`: the largest `δ ≤ 1` with `contractionFactor ≤ ½`. -/
noncomputable def delta4 (Λ α Mhat : ℝ) : ℝ :=
  sSup {d : ℝ | 0 ≤ d ∧ d ≤ 1 ∧ contractionFactor Λ α Mhat d ≤ 1 / 2}

theorem contractionFactor_mono {Λ α Mhat : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hM : 0 ≤ Mhat)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    contractionFactor Λ α Mhat a ≤ contractionFactor Λ α Mhat b := by
  unfold contractionFactor
  have hA : 0 ≤ ctxAb1CA α := (ctxAb1_constants_nonneg hα).2.2.le
  have hc : 0 ≤ cA α := by
    unfold cA
    have : 0 < 1 - α := by linarith [hα.2]
    positivity
  have hk : 0 ≤ kK Λ α Mhat ^ 4 := by positivity
  have hX : 0 ≤ cX1 Λ α Mhat := by
    unfold cX1; positivity
  have he : 0 ≤ 1 - (α - 1 / 2) := by linarith [hα.2]
  have h1 : a ^ (1 - (α - 1 / 2)) ≤ b ^ (1 - (α - 1 / 2)) :=
    Real.rpow_le_rpow ha hab he
  refine mul_le_mul_of_nonneg_left ?_ hA
  have : 0 ≤ 1344 * Mhat * kK Λ α Mhat ^ 4 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hab this, mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * cX1 Λ α Mhat)]

theorem contractionFactor_continuous (Λ α Mhat : ℝ) (hα : 1 / 2 < α ∧ α < 1) :
    Continuous (contractionFactor Λ α Mhat) := by
  unfold contractionFactor
  have he : 0 ≤ 1 - (α - 1 / 2) := by linarith [hα.2]
  exact continuous_const.mul ((continuous_const.mul continuous_id).add
    (continuous_const.mul (Real.continuous_rpow_const he)))

/-- Characterisation of `δ₄`: every `0 ≤ δ ≤ δ₄(M̂)` satisfies `contractionFactor ≤ ½`
(and `δ₄ ≤ 1`). -/
theorem contractionFactor_le_half_of_le_delta4 {Λ α Mhat δ : ℝ} (hα : 1 / 2 < α ∧ α < 1)
    (hM : 0 ≤ Mhat) (hδ0 : 0 ≤ δ) (hδ : δ ≤ delta4 Λ α Mhat) :
    contractionFactor Λ α Mhat δ ≤ 1 / 2 := by
  set S := {d : ℝ | 0 ≤ d ∧ d ≤ 1 ∧ contractionFactor Λ α Mhat d ≤ 1 / 2} with hS
  have h0 : contractionFactor Λ α Mhat 0 = 0 := by
    unfold contractionFactor
    have he : 1 - (α - 1 / 2) ≠ 0 := by
      have : 0 < 1 - (α - 1 / 2) := by linarith [hα.2]
      exact this.ne'
    rw [Real.zero_rpow he]
    ring
  have hne : S.Nonempty := ⟨0, le_rfl, zero_le_one, by rw [h0]; norm_num⟩
  have hbdd : BddAbove S := ⟨1, fun d hd => hd.2.1⟩
  have hcl : IsClosed S := by
    have : S = Icc 0 1 ∩ (contractionFactor Λ α Mhat) ⁻¹' Iic (1 / 2) := by
      ext d; simp [hS, and_assoc]
    rw [this]
    exact isClosed_Icc.inter (isClosed_Iic.preimage (contractionFactor_continuous Λ α Mhat hα))
  have hmem : delta4 Λ α Mhat ∈ S := hcl.csSup_mem hne hbdd
  exact (contractionFactor_mono hα hM hδ0 hδ).trans hmem.2.2

end CriticalCollapse.Ctr220
