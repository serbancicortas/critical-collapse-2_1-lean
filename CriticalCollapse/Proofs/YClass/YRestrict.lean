module

public import CriticalCollapse.Proofs.YClass.Basic

/-!
# Restriction of the vertex-weighted class `𝒴`

The restriction statement requested by §4: restriction
from `[0,b]` to `[0,a]` preserves `MemY` and does not increase its norm. -/

@[expose] public section

namespace CriticalCollapse
namespace YClass

open Set

/-- On `[0,a]`, within derivatives of a smooth function agree with its derivatives on
`[0,b]` when `0 < a ≤ b`. -/
theorem iteratedDerivWithin_Icc_restrict {a b : ℝ} {f : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hf : ContDiffOn ℝ 2 f (Icc 0 b))
    {n : ℕ} (hn : n ≤ 2) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) a) :
    iteratedDerivWithin n f (Icc 0 a) x = iteratedDerivWithin n f (Icc 0 b) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      have hn' : n < 2 := by omega
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ]
      have hEq : EqOn (iteratedDerivWithin n f (Icc 0 a))
          (iteratedDerivWithin n f (Icc 0 b)) (Icc 0 a) :=
        fun y hy => ih (by omega) hy
      rw [derivWithin_congr hEq (hEq hx)]
      apply derivWithin_subset (Icc_subset_Icc le_rfl hab)
        (uniqueDiffOn_Icc ha x hx)
      exact (hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hn')
        (uniqueDiffOn_Icc (lt_of_lt_of_le ha hab))) x
        ⟨hx.1, hx.2.trans hab⟩

/-- Graph consumer bridge: restricting a `𝒴` function from `[0,b]` to `[0,a]` preserves
membership and does not increase the `𝒴` norm. -/
theorem memY_restrict {α a b : ℝ} {f : ℝ → ℝ}
    (hf : MemY α b f) (ha : 0 < a) (hab : a ≤ b) :
    MemY α a f ∧ yNorm α a f ≤ yNorm α b f := by
  have hderiv (n : ℕ) (hn : n ≤ 2) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) a) :=
    iteratedDerivWithin_Icc_restrict ha hab hf.1 hn hx
  have hsm : ContDiffOn ℝ 2 f (Icc 0 a) := hf.1.mono (Icc_subset_Icc le_rfl hab)
  have hwsub : wSet 2 α a f ⊆ wSet 2 α b f := by
    rintro q ⟨x, y, hx0, hxa, hy0, hya, hxy, hxy2, rfl⟩
    refine ⟨x, y, hx0, hxa.trans hab, hy0, hya.trans hab, hxy, hxy2, ?_⟩
    rw [hderiv 2 le_rfl x ⟨hx0.le, hxa⟩, hderiv 2 le_rfl y ⟨hy0, hya⟩]
  have hbdd : BddAbove (wSet 2 α a f) := hf.2.mono hwsub
  have hck : ckNorm 2 a f ≤ ckNorm 2 b f := by
    apply Real.sSup_le
    · rintro q ⟨n, hn, x, hx, rfl⟩
      exact le_csSup (bddAbove_ckSet hf.1)
        ⟨n, hn, x, ⟨hx.1, hx.2.trans hab⟩,
          congrArg abs (hderiv n hn x hx)⟩
    · exact ckNorm_nonneg
  have hsemi : ySemi α a f ≤ ySemi α b f := by
    apply Real.sSup_le
    · rintro q hq
      exact le_csSup hf.2 (hwsub hq)
    · exact ySemi_nonneg
  refine ⟨⟨hsm, hbdd⟩, ?_⟩
  exact add_le_add hck hsemi

end YClass
end CriticalCollapse
