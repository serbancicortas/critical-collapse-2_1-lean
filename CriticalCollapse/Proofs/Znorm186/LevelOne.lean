module

public import CriticalCollapse.Proofs.Znorm186.RepresentationL1
public import CriticalCollapse.Proofs.CtxSmall2.Absorption
public import CriticalCollapse.Proofs.Znorm186.SourceNormL1

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 CtxSmall3 CtxSmall CtxSmall2 SmallSet2 Loc4 Loc4b CentreExt DoubleNull DsS3
open Abel GtCt14
open scoped ENNReal

/-- Graph node CTX-L1 (219–233), clause (a):
the level-one Z size of every U_J solution is bounded by
`2 C_A [F']_β + 1` under the exact source width threshold.
No finiteness or global differentiability premise is imposed. -/
theorem ctxL1_levelOne {Λ t₀ δ α k : ℝ} {F : ℝ → ℝ}
    (_hΛ : Λ < 0) (hδ : 0 < δ) (hα : 1/2 < α) (hα1 : α < 1)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hwidth : δ ≤ min 1 ((1500*k^5)^(-(1/(1-(α-1/2)))))) :
    levelOneSize α (deltaJ t₀ δ) X ≤
      ENNReal.ofReal (2*cA α) * holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
        (iteratedDerivWithin 1 F (Icc t₀ (t₀+δ))) + 1 := by
  let H := holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
    (iteratedDerivWithin 1 F (Icc t₀ (t₀+δ)))
  have hCA : 0 < cA α := by unfold cA; positivity
  by_cases hH : H = ⊤
  · change _ ≤ ENNReal.ofReal (2*cA α)*H+1
    rw [hH, ENNReal.mul_top (by exact ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity)))]
    simp
  have hzfin := ctxL1_finite hδ hα1 hX
  let z := (levelOneSize α (deltaJ t₀ δ) X).toReal
  have hz0 : 0 ≤ z := ENNReal.toReal_nonneg
  have hz : levelOneSize α (deltaJ t₀ δ) X ≤ ENNReal.ofReal z := by
    rw [ENNReal.ofReal_toReal hzfin.ne]
  have hk := hκ.1
  have hk0 : 0 < k := by linarith
  have hδ1 := hwidth.trans (min_le_left _ _)
  have hraw := ctxL1_representation_estimate hδ hδ1 hα hα1 hz0 hF
    (lt_top_iff_ne_top.mpr hH) hX hκ hz
  have heq : ENNReal.ofReal (cA α)*H = ENNReal.ofReal (cA α*H.toReal) := by
    rw [ENNReal.ofReal_mul hCA.le, ENNReal.ofReal_toReal hH]
  change levelOneSize α (deltaJ t₀ δ) X ≤ ENNReal.ofReal (cA α)*H+
    ENNReal.ofReal (750*k^5*δ^(1-(α-1/2))*(1+z)) at hraw
  rw [heq,← ENNReal.ofReal_add (by positivity) (by positivity)] at hraw
  have hreal : z ≤ cA α*H.toReal + 750*(k^5*δ^(1-(α-1/2)))*(1+z) := by
    have h := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hraw
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    dsimp [z]
    nlinarith [h]
  have hsmall := ctxL1_threshold_coefficient hk0 hδ.le (show α-1/2 < 1 by linarith)
    (hwidth.trans (min_le_right _ _))
  have habs := ctxL1_absorb hz0 (show 750*(k^5*δ^(1-(α-1/2))) ≤ 1/2 by nlinarith) hreal
  calc levelOneSize α (deltaJ t₀ δ) X = ENNReal.ofReal z := (ENNReal.ofReal_toReal hzfin.ne).symm
    _ ≤ ENNReal.ofReal (2*(cA α*H.toReal)+1) := ENNReal.ofReal_le_ofReal habs
    _ = ENNReal.ofReal (2*cA α)*H+1 := by
      rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_one,
        show 2*(cA α*H.toReal) = (2*cA α)*H.toReal by ring,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hH]

/-- Graph node CTX-L1: both source clauses,
under the exact width threshold, with no added finiteness premise.
The X¹ norm is the displayed sum of value and first-order quantities. -/
theorem ctxL1 {Λ t₀ δ α k : ℝ} {F : ℝ → ℝ}
    (hΛ : Λ < 0) (hδ : 0 < δ) (hα : 1/2 < α) (hα1 : α < 1)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hwidth : δ ≤ min 1 ((1500*k^5)^(-(1/(1-(α-1/2)))))) :
    levelOneSize α (deltaJ t₀ δ) X ≤
      ENNReal.ofReal (2*cA α) * holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
        (iteratedDerivWithin 1 F (Icc t₀ (t₀+δ))) + 1 ∧
    supNorm (deltaJ t₀ δ) (sideS (scalarSource t₀ δ X)) +
      c1Semi (deltaJ t₀ δ) (sideS (scalarSource t₀ δ X)) +
      c3xWeightedDerivativeSize 1 α (deltaJ t₀ δ) (sideS (scalarSource t₀ δ X)) ≤
      ENNReal.ofReal (80*k^3*δ^(1-(α-1/2))) * (1+levelOneSize α (deltaJ t₀ δ) X) := by
  refine ⟨ctxL1_levelOne hΛ hδ hα hα1 hF hX hκ hwidth, ?_⟩
  have hfin := ctxL1_finite hδ hα1 hX
  have hz : levelOneSize α (deltaJ t₀ δ) X ≤
      ENNReal.ofReal (levelOneSize α (deltaJ t₀ δ) X).toReal := by
    rw [ENNReal.ofReal_toReal hfin.ne]
  have hS := ctxL1_sourceNorm hδ (hwidth.trans (min_le_left _ _)) hα hα1
    ENNReal.toReal_nonneg hX hκ hz
  refine hS.trans_eq ?_
  have hk0 : 0 ≤ k := by linarith [hκ.1]
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 80*k^3*δ^(1-(α-1/2))),
    ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1) ENNReal.toReal_nonneg,
    ENNReal.ofReal_one, ENNReal.ofReal_toReal hfin.ne]

end CriticalCollapse.Znorm186
