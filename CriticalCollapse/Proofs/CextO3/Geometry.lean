module

public import CriticalCollapse.Proofs.CextO3.TopGlue

@[expose] public section

namespace CriticalCollapse.CextO3

open Set CentreExt CextO2

/-- Graph node GT-CT-PERS-L, geometric GLUE input:
the closed centre triangle is closed in the coordinate plane. -/
theorem centreTriangle_isClosed (a b : ℝ) : IsClosed (centreTriangle a b) := by
  unfold centreTriangle
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_snd).inter
      (isClosed_le continuous_snd continuous_const))

/-- Graph node GT-CT-PERS-L, geometric GLUE input:
the far rectangle is closed. -/
theorem farBand_isClosed (ε τ : ℝ) : IsClosed (farBand ε τ) := by
  unfold farBand
  exact isClosed_Icc.prod isClosed_Icc

/-- Graph node GT-CT-PERS-L, geometric GLUE input:
the far rectangle is convex. -/
theorem farBand_convex (ε τ : ℝ) : Convex ℝ (farBand ε τ) := by
  unfold farBand
  exact (convex_Icc _ _).prod (convex_Icc _ _)

/-- Graph node GT-CT-PERS-L, geometric GLUE input:
the far rectangle has unique within derivatives when both side lengths are positive. -/
theorem farBand_uniqueDiff {ε τ : ℝ} (hε : 0 < ε) (hτ : 3*ε < τ) :
    UniqueDiffOn ℝ (farBand ε τ) := by
  unfold farBand
  exact (uniqueDiffOn_Icc (by linarith)).prod (uniqueDiffOn_Icc (by linarith))

/-- Graph node GT-CT-PERS-L, geometric GLUE input:
the pullback of a closed set by the linear centre chart is closed. -/
theorem rhoTDomain_isClosed {S : Set (ℝ × ℝ)} (hS : IsClosed S) :
    IsClosed (rhoTDomain S) := by
  rw [rhoTDomain, ← coe_rhoTInvLinear]
  exact hS.preimage rhoTInvLinear.continuous

/-- Graph node GT-CT-PERS-L, geometric GLUE input:
the pullback of a convex set by the linear centre chart is convex. -/
theorem rhoTDomain_convex {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) :
    Convex ℝ (rhoTDomain S) := by
  rw [rhoTDomain, ← coe_rhoTInvLinear]
  exact hS.linear_preimage rhoTInvLinear.toLinearMap

/-- Graph node GT-CT-PERS-L, model-coordinate three-piece cover
: the chart respects the exact old/far/near union. -/
theorem rhoTDomain_threePieceCover {ε τ : ℝ} (hε : 0 ≤ ε) (hτ : 3*ε ≤ τ) :
    rhoTDomain (centreTriangle 0 τ) =
      rhoTDomain (centreTriangle 0 (τ-ε)) ∪
      rhoTDomain (farBand ε τ) ∪ rhoTDomain (nearTriangle ε τ) := by
  rw [gtCtPersL_threePieceCover hε hτ]
  rfl

end CriticalCollapse.CextO3
