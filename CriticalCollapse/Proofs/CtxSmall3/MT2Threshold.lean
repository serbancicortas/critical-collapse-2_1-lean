module

public import CriticalCollapse.Proofs.CtxSmall2.Absorption

@[expose] public section

namespace CriticalCollapse.CtxSmall3

/-- The source lower-order factor constant `ℓ=64k³(1+z₁)` of
 and CTX-MT2. -/
noncomputable def mt2Ell (k z₁ : ℝ) : ℝ := 64*k^3*(1+z₁)

/-- The source level-two absorption coefficient
`c_T2=3·10⁴(1+C_A)C_A2 ℓ⁸`,. -/
noncomputable def mt2C (C_A C_A2 k z₁ : ℝ) : ℝ :=
  30000*(1+C_A)*C_A2*(mt2Ell k z₁)^8

/-- The exact CTX-MT2 width threshold of;
`C_A` and `C_A2` are fixed operator constants, so its variable inputs
are only `(k,z₁)`. -/
noncomputable def mt2Delta (β C_A C_A2 k z₁ : ℝ) : ℝ :=
  min 1 (min (28*k^3)⁻¹
    ((2*mt2C C_A C_A2 k z₁)^(-(1/(1-β)))))

/-- Graph node CTX-MT2: the exact source
threshold is positive, and its dependence on lower-order data is explicit. -/
theorem ctxMt2_threshold_pos {β C_A C_A2 k z₁ : ℝ}
    (hk : 1 ≤ k) (hz : 0 ≤ z₁) (hA : 0 ≤ C_A)
    (hA2 : 0 < C_A2) (_hβ : β < 1) :
    0 < mt2Delta β C_A C_A2 k z₁ := by
  have hℓ : 0 < mt2Ell k z₁ := by
    dsimp [mt2Ell]
    positivity
  have hc : 0 < mt2C C_A C_A2 k z₁ := by
    dsimp [mt2C]
    positivity
  dsimp [mt2Delta]
  apply lt_min (by norm_num)
  apply lt_min
  · exact inv_pos.mpr (by positivity)
  · exact Real.rpow_pos_of_pos (by positivity) _

/-- Graph node CTX-MT2: one allowed width
enforces both numerical absorptions used in conclusions (a) and (b). -/
theorem ctxMt2_threshold_both {β C_A C_A2 k z₁ δ : ℝ}
    (hk : 1 ≤ k) (hz : 0 ≤ z₁) (hA : 0 ≤ C_A)
    (hA2 : 0 < C_A2) (hβ : β < 1)
    (hδ : 0 ≤ δ) (hw : δ ≤ mt2Delta β C_A C_A2 k z₁) :
    28*k^3*δ ≤ 1 ∧
      mt2C C_A C_A2 k z₁ * δ^(1-β) ≤ 1/2 := by
  have hc : 0 < mt2C C_A C_A2 k z₁ := by
    have hℓ : 0 < mt2Ell k z₁ := by
      dsimp [mt2Ell]
      positivity
    dsimp [mt2C]
    positivity
  have hw1 : δ ≤ (28*k^3)⁻¹ :=
    (le_trans hw (min_le_right _ _)).trans (min_le_left _ _)
  have hw2 : δ ≤ (2*mt2C C_A C_A2 k z₁)^(-(1/(1-β))) :=
    (le_trans hw (min_le_right _ _)).trans (min_le_right _ _)
  constructor
  · have hkp : 0 < 28*k^3 := by positivity
    have hh := mul_le_mul_of_nonneg_left hw1 hkp.le
    have heq : (28*k^3)*(28*k^3)⁻¹ = (1:ℝ) := mul_inv_cancel₀ hkp.ne'
    nlinarith
  · exact CtxSmall2.ctxMt2_threshold_coefficient hc hδ hβ hw2

end CriticalCollapse.CtxSmall3
