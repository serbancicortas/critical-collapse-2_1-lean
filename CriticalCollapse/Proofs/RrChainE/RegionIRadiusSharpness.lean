module

public import CriticalCollapse.Proofs.RrChainA.AnomalyLower
public import CriticalCollapse.Proofs.GammaCe.GammaFormula

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set GammaCe NCData Ri211 DoubleNull

/-- RR-F1-RI, radius sharpness (RR-F1-DOWNSTREAM §§0, 2.3 C1). The background positive lower bound for the
second outgoing radius jet is inherited by the actual perturbed field on
the prescribed cone, including its right endpoint. The transfer uses
the exact cone radius data and differentiation within the closed cone. -/
theorem rrF1RI_radiusSharpnessOnCone {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ b > 0, ∃ U > 0, U ≤ 1 ∧ ∀ c uIn a z eps : ℝ,
    c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → uIn < 0 → |uIn| ≤ U →
    ∀ S : NonCollapsingSolutionData a z eps Λ,
    S.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
    HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
    ∀ v ∈ Icc a z, |v| ≤ |a|/4 →
    b * |Λ| * |a|^(c^2+2) * |v|^(-c^2-1) ≤
      partialV S.domainEps (partialV S.domainEps S.radiusEps) (a,v) := by
  obtain ⟨b,hb,U,hU,hU1,H⟩ := RrChainA.rrF1H_backgroundRadiusLower hn hΛ
  refine ⟨b,hb,U,hU,hU1,?_⟩
  intro c uIn a z eps hc huIn hcut S hdom hCenter v hv hquarter
  have hB := S.cone v hv
  have hE := S.coneEps v hv
  have hs : IsDoubleNullSolution 2 Λ S.domain S.OmegaSq S.radius S.phi :=
    ⟨le_rfl,S.solution.2.1,S.solution.2.2.1.of_le (by norm_num),
      S.solution.2.2.2.1.of_le (by norm_num),S.solution.2.2.2.2.1.of_le (by norm_num),
      S.solution.2.2.2.2.2⟩
  have hLower := H c uIn hc huIn hcut S.OmegaSq S.radius S.phi
    (hdom ▸ hs) (hdom ▸ hCenter) (a,v) (hdom ▸ hB) hquarter
  rw [← hdom] at hLower
  have hDiffB := differentiableWithinAt_partialV
    (S.solution.2.2.2.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)) S.solution.2.1 hB
  have hDiffE := differentiableWithinAt_partialV
    (S.solutionEps.2.2.2.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)) S.solutionEps.2.1 hE
  have hTraceB := trace_hasDerivWithinAt S.cone hDiffB
  have hTraceE := trace_hasDerivWithinAt S.coneEps hDiffE
  have hEq := (hTraceB.congr_of_mem (fun _ hw => S.dRadius_eq hw) hv)
  have hSecond := (uniqueDiffOn_Icc S.hab v hv).eq_deriv _ hTraceE hEq
  exact hLower.trans_eq hSecond.symm

end CriticalCollapse.RrChainE
