module

public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.FrozenCarriers
public import CriticalCollapse.Proofs.BdFam.Families

@[expose] public section

namespace CriticalCollapse.Cond

open Set BdFam

/-- The eight comparison families and the two order-zero rows give the
frozen Bondi comparison clause. The remainder is zero on the zero edge. -/
theorem regionIIEpsilonPart2_frozenBondiComparisons
    {P_full S2T : Set (ℝ × ℝ)} {Ω2BgV rBgV φBgV Ω2Tε rTε φTε : ℝ × ℝ → ℝ}
    {q0 qε : ℝ × ℝ} {u ε η α C rem : ℝ}
    (h : ∀ q : KFamily,
      |q.value S2T Ω2Tε rTε φTε qε - q.scale ε * q.value P_full Ω2BgV rBgV φBgV q0| ≤
        C * (ε * |u| ^ (-q.weight - η) + rem))
    (hBar : |lapseGammaBar S2T rTε qε - lapseGammaBar P_full rBgV q0| ≤
      C * (ε * |u| ^ (2 - η)))
    (hNull : |partialU S2T φTε qε - (1 - ε) * partialU P_full φBgV q0| ≤
      C * (ε * |u| ^ (1 - α - η))) :
    let γTε := lapseGamma S2T Ω2Tε rTε
    let γV_bg := lapseGamma P_full Ω2BgV rBgV
    let γBarTε := lapseGammaBar S2T rTε
    let γBarV_bg := lapseGammaBar P_full rBgV
    |γTε qε - γV_bg q0| ≤
      C * (ε * |u| ^ (-2 - η) + rem) ∧
    |bondiDr1 S2T rTε γTε qε - bondiDr1 P_full rBgV γV_bg q0| ≤
      C * (ε * |u| ^ (-3 - η) + rem) ∧
    |bondiDr2 S2T rTε γTε qε - bondiDr2 P_full rBgV γV_bg q0| ≤
      C * (ε * |u| ^ (-4 - η) + rem) ∧
    |γBarTε qε - γBarV_bg q0| ≤ C * (ε * |u| ^ (2 - η)) ∧
    |bondiDr1 S2T rTε γBarTε qε - bondiDr1 P_full rBgV γBarV_bg q0| ≤
      C * (ε * |u| ^ (-1 - η) + rem) ∧
    |bondiDr2 S2T rTε γBarTε qε - bondiDr2 P_full rBgV γBarV_bg q0| ≤
      C * (ε * |u| ^ (-2 - η) + rem) ∧
    |bondiDr1 S2T rTε φTε qε - (1 - ε) * bondiDr1 P_full rBgV φBgV q0| ≤
      C * (ε * |u| ^ (-1 - η) + rem) ∧
    |bondiDr2 S2T rTε φTε qε - (1 - ε) * bondiDr2 P_full rBgV φBgV q0| ≤
      C * (ε * |u| ^ (-2 - η) + rem) ∧
    |partialU S2T φTε qε - (1 - ε) * partialU P_full φBgV q0| ≤
      C * (ε * |u| ^ (1 - α - η)) ∧
    |bondiDr1 S2T rTε (partialU S2T φTε) qε -
        (1 - ε) * bondiDr1 P_full rBgV (partialU P_full φBgV) q0| ≤
      C * (ε * |u| ^ (-2 - η) + rem) := by
  intro γTε γV_bg γBarTε γBarV_bg
  have g0 := h (.gamma 0)
  have g1 := h (.gamma 1)
  have g2 := h (.gamma 2)
  have b1 := h (.gammabar 0)
  have b2 := h (.gammabar 1)
  have f1 := h (.scalar 0)
  have f2 := h (.scalar 1)
  have n1 := h .radialNull
  simp only [γTε, γV_bg, γBarTε, γBarV_bg, lapseGamma, lapseGammaBar,
    bondiDr1, bondiDr2]
  norm_num [KFamily.value, KFamily.scale, KFamily.weight, Gt36.bondiGamma,
    Gt36.bondiGammabar, BdBondi.radial] at g0 g1 g2 b1 b2 f1 f2 n1
  exact ⟨g0,g1,g2,hBar,b1,b2,f1,f2,hNull,n1⟩

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_frozenBondiComparisons
