module

public import CriticalCollapse.Proofs.Prio7.IntrinsicWeights
public import CriticalCollapse.Proofs.Prio7.SourceDeltaContract

@[expose] public section
namespace CriticalCollapse.Prio7
open Set NCData GammaCe RiEps Ri211 Elem Rrx294

/-- Graph node RR-63-DC2 (RR-63D-C2, section 0.1, S and S-prime):
the two intrinsic radius weights are at most one everywhere on the actual
source epsilon region. The background cutoff is fixed before uRR, epsRR
and the original cone/epsilon indices. Source domain inclusion is derived;
no radius comparison or intrinsic weight estimate is assumed. -/
theorem rr63Dc2_sourceIntrinsicWeights {n : ℕ} {L : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) :
    ∃ U > 0, U ≤ 1 ∧
    ∀ uRR epsRR : ℝ, uRR ≤ U → epsRR ≤ 1/16 →
      epsRR ≤ 1/(16*(1+|Real.log (|L|)/Real.log 4|)) →
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn ∈ Ico (-uRR) (0 : ℝ),
    ∀ eps ∈ Ioo (0 : ℝ) (min epsRR (eps1 uIn)),
    ∀ S : NonCollapsingSolutionData (uEps eps) (epsilonSeam c L eps) eps L,
    S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
    S.domainEps = regionIEps uIn (uEps eps) c L eps →
    HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
    ∀ p ∈ S.domainEps,
      (S.radius p)^2*|p.1/p.2|^(c^2) ≤ 1 ∧
      S.radius p*|p.1| *|p.1/p.2|^(c^2) ≤ 1 := by
  obtain ⟨U,hU,hU1,H⟩ := rr63Dc2_intrinsicBackgroundWeights hn hL
  refine ⟨U,hU,hU1,?_⟩
  intro uRR epsRR huRR heRR heP4 c hc uIn hu eps he S hdom hdomE hd p hp
  have hcut : |uIn| ≤ U := by
    rw [abs_of_neg hu.2]
    linarith only [hu.1,huRR]
  have hcR := RrChainA.rrP_sourceParameterBounds hn hc
  have hsub : S.domainEps ⊆ S.domain := by
    rw [hdom,hdomE]
    exact RrChainA.rrP_enlargedRegionInclusion hL hcR.1 hcR.2 he.1
      ((he.2.trans_le (min_le_left _ _)).le.trans heRR)
      (by have := hcut.trans hU1; linarith only [this,neg_abs_le uIn])
      ((he.2.trans_le (min_le_left _ _)).le.trans heP4)
  have hs := S.solution
  rw [hdom] at hs hd
  exact H c uIn hc hu.2 hcut S.OmegaSq S.radius S.phi hs hd p (hdom ▸ hsub hp)

end CriticalCollapse.Prio7
