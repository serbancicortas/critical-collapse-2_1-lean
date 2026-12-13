module

public import CriticalCollapse.Proofs.YClass.YRestrict

/-!
# Restriction of the third-order vertex-weighted class `𝒴³`

The `MemY3`/`y3Norm` restriction bridge requested by §4 L.63.
-/

@[expose] public section

namespace CriticalCollapse
namespace YClass

open Set

/-- Graph node CX7-MEMY3: restricting a
`𝒴³` function from `[0,b]` to `[0,a]` preserves membership and does not increase its norm. -/
theorem memY3_restrict {α a b : ℝ} {f : ℝ → ℝ}
    (hf : MemY3 α b f) (ha : 0 < a) (hab : a ≤ b) :
    MemY3 α a f ∧ y3Norm α a f ≤ y3Norm α b f := by
  have hf2 : ContDiffOn ℝ 2 f (Icc 0 b) := hf.1.of_le (by norm_num)
  have hderiv (n : ℕ) (hn : n ≤ 3) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) a) :
      iteratedDerivWithin n f (Icc 0 a) x = iteratedDerivWithin n f (Icc 0 b) x := by
    by_cases hn2 : n ≤ 2
    · exact iteratedDerivWithin_Icc_restrict ha hab hf2 hn2 hx
    · have hn3 : n = 3 := by omega
      subst n
      change iteratedDerivWithin (2 + 1) f (Icc 0 a) x =
        iteratedDerivWithin (2 + 1) f (Icc 0 b) x
      rw [iteratedDerivWithin_succ]
      conv_rhs => rw [iteratedDerivWithin_succ]
      have hEq : EqOn (iteratedDerivWithin 2 f (Icc 0 a))
          (iteratedDerivWithin 2 f (Icc 0 b)) (Icc 0 a) :=
        fun y hy => iteratedDerivWithin_Icc_restrict ha hab hf2 (by norm_num) hy
      rw [derivWithin_congr hEq (hEq hx)]
      apply derivWithin_subset (Icc_subset_Icc le_rfl hab)
        (uniqueDiffOn_Icc ha x hx)
      exact (hf.1.differentiableOn_iteratedDerivWithin (by norm_num)
        (uniqueDiffOn_Icc (lt_of_lt_of_le ha hab))) x
        ⟨hx.1, hx.2.trans hab⟩
  have hsm : ContDiffOn ℝ 3 f (Icc 0 a) := hf.1.mono (Icc_subset_Icc le_rfl hab)
  have hwsub : wSet 3 α a f ⊆ wSet 3 α b f := by
    rintro q ⟨x, y, hx0, hxa, hy0, hya, hxy, hxy2, rfl⟩
    refine ⟨x, y, hx0, hxa.trans hab, hy0, hya.trans hab, hxy, hxy2, ?_⟩
    rw [hderiv 3 le_rfl x ⟨hx0.le, hxa⟩, hderiv 3 le_rfl y ⟨hy0, hya⟩]
  have hbdd : BddAbove (wSet 3 α a f) := hf.2.mono hwsub
  have hck : ckNorm 3 a f ≤ ckNorm 3 b f := by
    apply Real.sSup_le
    · rintro q ⟨n, hn, x, hx, rfl⟩
      exact le_csSup (bddAbove_ckSet hf.1)
        ⟨n, hn, x, ⟨hx.1, hx.2.trans hab⟩,
          congrArg abs (hderiv n hn x hx)⟩
    · exact ckNorm_nonneg
  have hsemi : y3Semi α a f ≤ y3Semi α b f := by
    apply Real.sSup_le
    · rintro q hq
      exact le_csSup hf.2 (hwsub hq)
    · exact wSemi_nonneg
  refine ⟨⟨hsm, hbdd⟩, ?_⟩
  exact add_le_add hck hsemi

end YClass
end CriticalCollapse
