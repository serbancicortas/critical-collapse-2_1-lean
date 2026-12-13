module

public import CriticalCollapse.Proofs.B0ChainA.Regularity
public import CriticalCollapse.Section4.UCurve

@[expose] public section

namespace CriticalCollapse.B0ChainA

open Set B0 Elem

/-- Graph node B0-IN41, regularity-input
helper: the explicit smoothness, six pure-V extension clauses and the stated
r~|u| lower bound supply the compact-rectangle lower bound in Reg41Inputs.
This is a clause-level helper, not a conditional export of the whole IN41 node;
no named graph predecessor hypothesis is replaced by a fragment. -/
theorem in41_regularityInputs_fromSourceBounds {n : ℕ} (hn : 4 ≤ n)
    {Λ C_I : ℝ} (hΛ : Λ < 0) (hC : 0 < C_I)
    {uIn : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hSmooth : ∀ k : ℕ, 2 ≤ k →
      IsDoubleNullSolution k Λ (toUV n '' regionII n Λ uIn) Ω2 r φ)
    (hSix : ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      Reg41Ext (toUV n '' regionII n Λ uIn) (coneC0minus uIn)
        (reg41PureVWord (toUV n '' regionII n Λ uIn) j φ) ∧
      Reg41Ext (toUV n '' regionII n Λ uIn) (coneC0minus uIn)
        (reg41PureVWord (toUV n '' regionII n Λ uIn) j (fun p => Real.log (Ω2 p))))
    (hLower : ∀ p ∈ toUV n '' regionII n Λ uIn, C_I⁻¹ * |p.1| ≤ r p) :
    Reg41Inputs n Λ uIn Ω2 r φ := by
  refine ⟨hSmooth, ?_, hSix⟩
  intro u1 hu1 V1 hV1
  refine ⟨C_I⁻¹ * |u1|, mul_pos (inv_pos.mpr hC) (abs_pos.mpr hu1.ne), ?_⟩
  intro p hp
  have hpR := product_subset_regionII (by omega) hΛ hu1 hV1 hp
  have hp0 : p.1 < 0 := hp.1.2.trans_lt hu1
  have hh := hLower p hpR
  apply le_trans _ hh
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hC.le)
  rw [abs_of_neg hu1, abs_of_neg hp0]
  linarith [hp.1.2]

end CriticalCollapse.B0ChainA
