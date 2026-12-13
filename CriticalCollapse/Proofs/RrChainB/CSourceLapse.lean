module

public import CriticalCollapse.Proofs.RrChainB.CBootstrapSource
public import CriticalCollapse.Proofs.RrChainB.CLapseMajorant

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData GammaCe Ri211 RiEps Elem

/-- RR-63-C and the Region I continuation input for RR-63-DC2-I2
(P63-65-RERUNS §3.3): the closed difference bootstrap bounds the
actual lapse on prescribed source fields. The majorant uses only the
fixed background and coordinates, so it is independent of the choice
of covered incoming slice. -/
theorem rr63C_sourceLapseMajorant {n : ℕ} {L theta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ)))) :
    ∃ C > 0, ∃ U > 0, U ≤ 1/2 ∧ ∃ e > 0, e ≤ 1/16 ∧
      e ≤ 1/(16*(1+|Real.log (|L|)/Real.log 4|)) ∧
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let g := fun q => S.OmegaSq q/partialV S.domain S.radius q
      ∀ p ∈ S.domainEps,
        S.OmegaEpsSq p ≤
          Real.exp (C*eps*|p.1|^(2-c^2*(c^2+1)-4*theta)+
            |eps*(2-eps)*Real.log 2|+(1-eps)^2*|Real.log (g p)|)*
          (|partialV S.domain S.radius p|+C*eps*(S.radius p)^2*|p.1/p.2|^(c^2+theta)) := by
  obtain ⟨C,hC,UC,hUC,eC,heC,HC⟩ := rr63C_sourceContract hn hL ht
  let U := min UC (1/2)
  let eP := 1/(16*(1+|Real.log (|L|)/Real.log 4|))
  let e := min eC (min (1/16:ℝ) eP)
  refine ⟨C,hC,U,lt_min hUC (by norm_num),min_le_right _ _,e,
    lt_min heC (lt_min (by norm_num) (by dsimp [eP]; positivity)),
    (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _),?_⟩
  intro c hc uIn hu eps he S hdomB hdomE hdB hdE g p hp
  have huC : uIn ∈ Ico (-UC) (0:ℝ) :=
    ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have heC' : eps ∈ Ioo 0 (min eC (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (he.2.trans_le (min_le_right _ _))⟩
  have he16 : eps ≤ 1/16 :=
    he.2.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have heP' : eps ≤ eP :=
    he.2.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by
    linarith only [(Rrx294.rrP_parameterShifts hc0 hc1 he.1.le he16).2.2.2.1])
  have hsub : S.domainEps ⊆ S.domain := by
    rw [hdomB,hdomE]
    apply RrChainA.rrP_enlargedRegionInclusion hL hc0 hc1 he.1 he16
    · have hU := min_le_right UC (1/2:ℝ)
      linarith only [hu.1,hU]
    · exact heP'
  obtain ⟨_,hlog,hRV,_,_⟩ := HC c hc uIn huC eps heC' S hdomB hdomE hdB hdE p hp
  have hrv := rrF1D_epsilonOutgoing hL.le hce (uEps_neg he.1) S hdomE rfl hdE p hp
  have hEq : partialV S.domainEps (radiusDifference S.radius S.radiusEps) p =
      partialV S.domainEps S.radiusEps p-partialV S.domain S.radius p := by
    rw [show radiusDifference S.radius S.radiusEps = fun q => S.radiusEps q-S.radius q from rfl,
      partialV_sub (S.solutionEps.2.1 p hp)
        (S.solutionEps.2.2.2.1.differentiableOn (by norm_num) p hp)
        ((S.solution.2.2.2.1.differentiableOn (by norm_num) p (hsub hp)).mono hsub),
      Model2.partialV_subset hsub S.solutionEps.2.1 hp
        (S.solution.2.2.2.1.differentiableOn (by norm_num) p (hsub hp))]
  rw [hEq] at hRV
  apply rr63C_lapseFromGammaDifference
    (S.solutionEps.2.2.2.2.2.1 p hp) hrv _ hlog
  have H := (le_abs_self _).trans hRV
  have H' := le_abs_self (partialV S.domain S.radius p)
  linarith only [H,H']

end CriticalCollapse.RrChainB
