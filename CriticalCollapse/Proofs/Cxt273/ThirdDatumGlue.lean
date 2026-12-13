module

public import CriticalCollapse.Proofs.MiscSmall.WeightedGlue
public import CriticalCollapse.Proofs.CextO2.ConeData

@[expose] public section
namespace CriticalCollapse.Cxt273
open Set YClass MiscSmall ZClass
open scoped ENNReal

/-- Graph node C3-UPG#restart-datum, overlap step: an old Y3 datum and a C3,alpha
continuation on the overlapping far interval give one finite Y3 datum.
The displayed bound includes all pairs straddling the overlap and makes
no uniformity claim for the third-order norm. -/
theorem c3Upg_restartDatum_glue {α L b c : ℝ} {f : ℝ → ℝ}
    (hα : 1/2 < α ∧ α < 1) (hc : 0 < c) (hcb : c < b) (hbL : b ≤ L)
    (hOld : MemY3 α b f) (hFar : ContDiffOn ℝ 3 f (Icc c L))
    (hH : holderSemi1 α (Icc c L) (iteratedDerivWithin 3 f (Icc c L)) < ⊤) :
    MemY3 α L f ∧
      y3Semi α L f ≤
        max (y3Semi α b f) (L^(1/2:ℝ)*
          (holderSemi1 α (Icc c L) (iteratedDerivWithin 3 f (Icc c L))).toReal) +
        2*L^(1/2:ℝ)*(b-c)^(-α)*supNorm L (iteratedDerivWithin 3 f (Icc 0 L)) := by
  have hb : 0 < b := hc.trans hcb
  have hL : 0 < L := hb.trans_le hbL
  have hFull := sw2Yglue_regular hcb hc hbL hOld.1 hFar
  let F := iteratedDerivWithin 3 f (Icc 0 L)
  let H := (holderSemi1 α (Icc c L) (iteratedDerivWithin 3 f (Icc c L))).toReal
  let H1 := y3Semi α b f
  let H2 := L^(1/2:ℝ)*H
  let M := supNorm L F
  have hH1 : 0 ≤ H1 := wSemi_nonneg
  have hH2 : 0 ≤ H2 := by dsimp [H2,H]; positivity
  have hM : 0 ≤ M := supNorm_nonneg
  have hC : 0 ≤ max H1 H2+2*L^(1/2:ℝ)*(b-c)^(-α)*M := by positivity
  have he1 := sw2Yglue_derivative_restrict hb le_rfl hbL hFull (show 3 ≤ 3 from le_rfl)
  have he2 := sw2Yglue_derivative_restrict (hcb.trans_le hbL) hc.le le_rfl hFull (show 3 ≤ 3 from le_rfl)
  have h1 : ∀ x ∈ Icc 0 b, ∀ y ∈ Icc 0 b, 0 < x → 0 < |x-y| → |x-y| ≤ x/2 →
      vertexQuotient α F x y ≤ H1 := by
    intro x hx y hy hx0 hxy hsmall
    unfold vertexQuotient F
    rw [← he1 hx,← he1 hy]
    exact le_csSup hOld.2 ⟨x,y,hx0,hx.2,hy.1,hy.2,hxy,hsmall,rfl⟩
  have h2 : ∀ x ∈ Icc c L, ∀ y ∈ Icc c L, 0 < x → 0 < |x-y| → |x-y| ≤ x/2 →
      vertexQuotient α F x y ≤ H2 := by
    intro x hx y hy hx0 hxy _
    have hdiff := abs_sub_le_holderSemi1 hH.ne hx hy
    have hxpow := Real.rpow_le_rpow hx0.le hx.2 (by norm_num : (0:ℝ) ≤ 1/2)
    unfold vertexQuotient F
    rw [← he2 hx,← he2 hy,div_le_iff₀ (Real.rpow_pos_of_pos hxy α)]
    calc x^(1/2:ℝ)*|iteratedDerivWithin 3 f (Icc c L) x-iteratedDerivWithin 3 f (Icc c L) y|
        ≤ L^(1/2:ℝ)*(H*|x-y|^α) := mul_le_mul hxpow hdiff (abs_nonneg _) (Real.rpow_nonneg hL.le _)
      _ = H2*|x-y|^α := by dsimp [H2]; ring
  have hBound := wSemi_le (m := 3) hC (by
    intro x y hx0 hxL hy0 hyL hxy hsmall
    have hh := sw2Yglue_quotient_bound hcb hc hbL (by linarith only [hα.1]) hH1 hH2 hM h1 h2
      (fun x hx => abs_le_supNorm hFull le_rfl hx) ⟨hx0.le,hxL⟩ ⟨hy0,hyL⟩ hx0 hxy hsmall
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hxy α)).mp hh)
  exact ⟨⟨hFull,hBound.1⟩,hBound.2⟩

end CriticalCollapse.Cxt273
