module

public import CriticalCollapse.Proofs.LocexU203.GgSmrNear
public import CriticalCollapse.Proofs.Loc4Thm171.DataNorms

@[expose] public section

namespace CriticalCollapse.Smr207

open Set Loc4 GtCt14 Flat Loc4Thm171

/-- GG-SMR setup: the maximum `C^j` interval norm of the datum on
a closed subinterval is at most the norm on the whole interval (the proof's
"κ_j ≥ max(1, ‖F|_{J'}‖_{C^j(J')}) for every J' ⊂ J"). -/
theorem subinterval_norm_le {t₀ δ α s : ℝ} (hδ : 0 < δ) (hs : 0 < s) {F : ℝ → ℝ} {j : ℕ}
    (hF : ContDiffOn ℝ j F (Icc t₀ (t₀ + δ))) (hα : t₀ ≤ α) (hαs : α + s ≤ t₀ + δ) :
    (flatIntervalCmNorm α s j F).toReal ≤ (flatIntervalCmNorm t₀ δ j F).toReal := by
  apply ENNReal.toReal_mono (intervalCkNorm_ne_top hδ hF)
  have hsub : Icc α (α + s) ⊆ Icc t₀ (t₀ + δ) := Icc_subset_Icc hα hαs
  have hu₁ : UniqueDiffOn ℝ (Icc α (α + s)) := uniqueDiffOn_Icc (by linarith)
  have hu₂ : UniqueDiffOn ℝ (Icc t₀ (t₀ + δ)) := uniqueDiffOn_Icc (by linarith)
  unfold flatIntervalCmNorm
  refine iSup_le fun k => ?_
  refine le_iSup_of_le k ?_
  unfold flatIntervalOrderSemi
  refine iSup_le fun x => iSup_le fun hx => ?_
  refine le_iSup_of_le x (le_iSup_of_le (hsub hx) ?_)
  have hFk : ContDiffOn ℝ k.1 F (Icc t₀ (t₀ + δ)) :=
    hF.of_le (by exact_mod_cast (by omega : k.1 ≤ j))
  have heq : iteratedDerivWithin k.1 F (Icc α (α + s)) x =
      iteratedDerivWithin k.1 F (Icc t₀ (t₀ + δ)) x := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_subset hsub hu₁ hu₂ hFk hx]
  rw [heq]

/-- The radius-form cutoff `δ_(m)[Mbar]` is positive for `Mbar ≥ 4`. -/
theorem radiusDeltaM_pos {M : ℝ} (hM : 4 ≤ M) (κ : ℕ → ℝ) (m : ℕ) :
    0 < radiusDeltaM M κ m := by
  have hMpos : 0 < M := by linarith
  have h14 : 0 < delta14 M := (delta14_properties hM le_rfl).1
  have hd : ∀ j, 0 < radiusDeltaSeq M κ j := by
    intro j
    unfold radiusDeltaSeq
    have hL : 0 < radiusLSeq M κ (j - 1) := by
      linarith [radiusLSeq_lower M κ (j - 1)]
    have hb : (0 : ℝ) < (Loc4.bConst j : ℝ) := by unfold Loc4.bConst; positivity
    positivity
  have hex : ∀ n, 0 < radiusExplicitUpTo M κ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | _ | _ | n
      · exact one_pos
      · exact one_pos
      · exact one_pos
      · exact lt_min (ih (n + 2) (by omega)) (hd _)
  unfold radiusDeltaM
  refine lt_min (lt_min one_pos (lt_min h14 ?_)) (hex _)
  positivity

end CriticalCollapse.Smr207
