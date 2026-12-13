module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace CriticalCollapse.Near256

/-- Graph node CTX-NEAR / GT-CT-PERS-L:
a positive absorption width is chosen from the fixed constants before
the development, fields or near triangle. -/
theorem ctxNear_absorption_width {C A p : ℝ} (hC : 0 < C) (hA : 0 < A) (hp : 0 < p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ δ → C*ℓ^p*A ≤ 1/2 := by
  let b := 1/(2*C*A)
  have hb : 0 < b := by dsimp [b]; positivity
  let δ := b^(1/p)
  have hδ : 0 < δ := Real.rpow_pos_of_pos hb _
  have hδp : δ^p = b := by
    dsimp [δ]
    rw [← Real.rpow_mul hb.le,one_div_mul_cancel hp.ne',Real.rpow_one]
  refine ⟨δ,hδ,?_⟩
  intro ℓ hℓ hℓδ
  have he : C*b*A = (1/2:ℝ) := by
    dsimp [b]
    field_simp
  calc C*ℓ^p*A ≤ C*δ^p*A := by gcongr
    _ = 1/2 := by rw [hδp,he]

end CriticalCollapse.Near256
