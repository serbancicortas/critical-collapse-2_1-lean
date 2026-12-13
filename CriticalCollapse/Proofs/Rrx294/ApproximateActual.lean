module

public import CriticalCollapse.Proofs.Rrx294.ApproximateAlgebra
public import CriticalCollapse.Proofs.GammaCe.GammaFormula

@[expose] public section
namespace CriticalCollapse.Rrx294
open Set Elem NCData GammaCe

/-- Graph node RR-65-1: the actual
source quotient lapse, rather than a lapse defined by scaling, satisfies
the G-power identity. The landed source Raychaudhuri/overlap proof supplies
the scaling relation; the cutoff factor is exactly between four and sixteen. -/
theorem rr651_actualQuotients {eps c Λ vC VC V0 V : ℝ}
    (D : NonCollapsingInteriorData (uEps eps) eps Λ)
    (E : NonCollapsingExteriorData D vC VC V0)
    (heps : 0 < eps) (heps1 : eps ≤ 1/16) (hV : V ∈ Icc VC V0) :
    |uEps eps| ^ ((cEps c eps) ^ 2) /
        (E.OmegaEpsSq (uEps eps, V) /
          partialV E.domainEps E.radiusEps (uEps eps, V)) =
      (2 * |uEps eps| ^ (c ^ 2) /
        (E.OmegaSq (uEps eps, V) / partialV E.domain E.radius (uEps eps, V))) ^
          ((1-eps)^2) / 2 ∧
    4 * |uEps eps| ^ ((cEps c eps) ^ 2 + 2) ≤
      (|uEps eps| ^ (c ^ 2 + 2)) ^ ((1-eps)^2) ∧
    (|uEps eps| ^ (c ^ 2 + 2)) ^ ((1-eps)^2) ≤
      16 * |uEps eps| ^ ((cEps c eps) ^ 2 + 2) := by
  let g := E.OmegaSq (uEps eps, V) / partialV E.domain E.radius (uEps eps, V)
  let gE := E.OmegaEpsSq (uEps eps, V) / partialV E.domainEps E.radiusEps (uEps eps, V)
  have hg : 0 < g := div_pos
    (E.solution.2.2.2.2.2.1 _ (E.cone V hV)) (E.dRadius_pos V hV)
  have hge : 0 < gE := by
    dsimp [gE]
    rw [E.dRadius_eq hV]
    exact div_pos (E.solutionEps.2.2.2.2.2.1 _ (E.coneEps V hV)) (E.dRadius_pos V hV)
  have hlog : Real.log gE = (1-eps)^2*Real.log g + eps*(2-eps)*Real.log 2 :=
    gammaFormulaOnCEps_exterior E V hV
  have hscale : gE = (2 : ℝ) ^ (eps*(2-eps)) * g ^ ((1-eps)^2) := by
    apply Real.log_injOn_pos hge (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos hg _))
    rw [Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne'
      (Real.rpow_pos_of_pos hg _).ne', Real.log_rpow (by norm_num), Real.log_rpow hg]
    linarith
  have hh := rr651 (c := c) heps heps1 hg
  change |uEps eps| ^ ((cEps c eps)^2) / gE = _ ∧ _
  rw [hscale]
  exact hh

end CriticalCollapse.Rrx294
