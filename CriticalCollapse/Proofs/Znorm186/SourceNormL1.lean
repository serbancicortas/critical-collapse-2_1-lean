module

public import CriticalCollapse.Proofs.Znorm186.SourcesL1
public import CriticalCollapse.Proofs.Znorm186.OperatorsL1
public import CriticalCollapse.Proofs.CtxSmall2.Absorption

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 CtxSmall3 CtxSmall CtxSmall2 SmallSet2 Loc4 Loc4b CentreExt DoubleNull DsS3
open Abel SideS SideS2
open scoped ENNReal

/-- Graph node CTX-L1 (235), clause (b): the source
correction has the exact X¹ bound. Its norm is stated directly as the
source's sum of value, first sup size and first Z seminorm (L.72). -/
theorem ctxL1_sourceNorm {Λ t₀ δ α k z₁ : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hα : 1/2 < α) (hα1 : α < 1)
    (hz₁ : 0 ≤ z₁)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hz : levelOneSize α (deltaJ t₀ δ) X ≤ ENNReal.ofReal z₁) :
    supNorm (deltaJ t₀ δ) (sideS (scalarSource t₀ δ X)) +
      c1Semi (deltaJ t₀ δ) (sideS (scalarSource t₀ δ X)) +
      c3xWeightedDerivativeSize 1 α (deltaJ t₀ δ) (sideS (scalarSource t₀ δ X)) ≤
      ENNReal.ofReal (80*k^3*δ^(1-(α-1/2))*(1+z₁)) := by
  let D := deltaJ t₀ δ
  let N := scalarSource t₀ δ X
  let d := δ^(1-(α-1/2))
  have hk := hκ.1
  have hk0 : 0 ≤ k := by linarith
  have hd : 0 ≤ d := Real.rpow_nonneg hδ.le _
  have hN := (ctxRepr_scalarEquation hδ hX).1.continuousOn
  have hN0 := ctxL1_scalarSource_sup hδ hX hκ
  have hNZ := ctxL1_scalarSource_zNorm hδ hδ1 hα hα1 hz₁ hX hκ hz
  have hS0 : supNorm D (sideS N) ≤ ENNReal.ofReal (δ*(2*k^3)) := by
    apply supNorm_le_ofReal
    intro p hp
    have h := abs_sideS_le_triangle hN hN0 p hp
    have hρ : 0 ≤ p.1 ∧ p.1 ≤ δ/2 := ⟨hp.1,hp.2.1⟩
    have hρ2 : p.1^2 ≤ δ^2/4 := by nlinarith [hρ.1,hρ.2]
    have hδ2 : δ^2 ≤ δ := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hρ2 (by positivity : 0 ≤ 2*k^3)
    have hmul2 := mul_le_mul_of_nonneg_right hδ2 (by positivity : 0 ≤ 2*k^3)
    nlinarith [pow_nonneg hk0 3]
  have hSfirst (j : Bool) : supNorm D (pd D j (sideS N)) ≤
      ENNReal.ofReal (δ*(2*k^3)) := by
    have h := (c3xDS hδ hδ1 hα hα1 true j hN
      (lt_of_le_of_lt le_add_self (lt_of_le_of_lt hNZ ENNReal.ofReal_lt_top))).1
    have h' : supNorm D (pd D j (sideS N)) ≤
        ENNReal.ofReal ((2/3)*δ)*supNorm D N := by
      cases j <;> exact h
    refine h'.trans ((mul_le_mul' le_rfl (supNorm_le_ofReal hN0)).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [mul_nonneg hδ.le (pow_nonneg hk0 3)]
  have hS1 : c1Semi D (sideS N) ≤ ENNReal.ofReal (δ*(2*k^3)) := by
    apply ctxL1_c1Semi_le
    intro j p hp
    have hb : ENNReal.ofReal |pd D j (sideS N) p| ≤ ENNReal.ofReal (δ*(2*k^3)) :=
      (le_iSup₂_of_le p hp le_rfl).trans (hSfirst j)
    have hreal := (ENNReal.ofReal_le_iff_le_toReal ENNReal.ofReal_ne_top).mp hb
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ δ*(2*k^3))] using hreal
  have hSS := operator_first_semi hδ hδ1 hα hα1 true hN
    (lt_of_le_of_lt hNZ ENNReal.ofReal_lt_top)
  change c3xWeightedDerivativeSize 1 α D (sideS N) ≤ _ at hSS
  refine (add_le_add (add_le_add hS0 hS1) (hSS.trans (mul_le_mul' le_rfl hNZ))).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply ctxL1_sourceNorm_arithmetic hk0 hδ.le hδ1 (by linarith : 0 ≤ α-1/2)
    (by linarith : α-1/2 < 1) hz₁ (le_refl _) (le_refl _)
  ring_nf
  exact le_rfl

end CriticalCollapse.Znorm186
