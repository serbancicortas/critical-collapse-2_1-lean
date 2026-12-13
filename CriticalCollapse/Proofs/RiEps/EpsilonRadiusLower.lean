module

public import CriticalCollapse.Proofs.RrChainB.SourceOutgoing

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull NCData Ri211 GammaCe RrChainB

/-- Graph nodes RIE-DU and RIE-BC3 (RIEOPEN-CLOSE §4.2,
RIEPS-CLOSE §5.2): the lower outgoing radius bound needed for transport
and Bondi conversion follows from the source data and the radius
equation. At the incoming endpoint it follows either from the centre
normalization or from equality with the background on the prescribed
cone. The estimate includes the centre and the corner. -/
theorem epsilon_radiusLower_from_sourceData {c K Lambda eps uIn a b : ℝ}
    (hLambda : Lambda ≤ 0) (hK : 0 < K) (hc : cEps c eps ≠ 0) (ha : a < 0)
    (S : NonCollapsingSolutionData a b eps Lambda)
    (hdomB : S.domain = regionK (c^2) K uIn)
    (hdomE : S.domainEps = regionIEps uIn a c Lambda eps)
    (hb : b = vCurveEps c Lambda eps a)
    {g gE : ℝ → ℝ}
    (hdB : HasCenterData S.domain g S.OmegaSq S.radius S.phi)
    (hdE : HasCenterData S.domainEps gE S.OmegaEpsSq S.radiusEps S.phiEps) :
    ∀ p ∈ S.domainEps,
      1/2 ≤ partialV S.domainEps S.radiusEps p ∧ (p.2-p.1)/2 ≤ S.radiusEps p := by
  have hBackground : ∀ p ∈ S.domain, 1/2 ≤ partialV S.domain S.radius p := by
    intro p hp
    have hpR : p ∈ regionK (c^2) K uIn := hdomB ▸ hp
    have htri := riaEs_region_triangle (sq_nonneg c) hK hpR
    have hseg : ∀ t ∈ Icc p.1 p.2, (t,p.2) ∈ S.domain := by
      intro t ht
      rw [hdomB]
      exact htri ⟨ht.1,ht.2,le_rfl⟩
    have hmono := rrF1D_outgoingTransport S.solution hLambda hpR.2.2.1 hseg
      (fun t ht => (hdB.1 (t,p.2) (hseg t ht)).1)
    rw [(hdB.2 (p.2,p.2) (hseg p.2 ⟨hpR.2.2.1,le_rfl⟩) rfl).1] at hmono
    exact hmono
  have hLower : ∀ p ∈ S.domainEps, 1/2 ≤ partialV S.domainEps S.radiusEps p := by
    intro p hp
    have hpR : p ∈ regionIEps uIn a c Lambda eps := hdomE ▸ hp
    let e := min p.2 a
    have hpe : p.1 ≤ e := le_min hpR.2.2.1 hpR.2.1
    have hseg : ∀ t ∈ Icc p.1 e, (t,p.2) ∈ S.domainEps := by
      intro t ht
      rw [hdomE]
      exact rr63Dc2I2_triangleInRegion hc ha hpR
        ⟨ht.1,ht.2.trans (min_le_right _ _),ht.2.trans (min_le_left _ _),le_rfl⟩
    suffices he : 1/2 ≤ partialV S.domainEps S.radiusEps (e,p.2) from he.trans
      (rrF1D_outgoingTransport S.solutionEps hLambda hpe hseg
        (fun t ht => (hdE.1 (t,p.2) (hseg t ht)).1))
    by_cases hle : p.2 ≤ a
    · have heq : e = p.2 := min_eq_left hle
      rw [(hdE.2 (e,p.2) (hseg e ⟨hpe,le_rfl⟩) heq).1]
    · have heq : e = a := min_eq_right (not_le.mp hle).le
      have hpEnd := hseg e ⟨hpe,le_rfl⟩
      rw [hdomE,heq] at hpEnd
      have hx : p.2 ∈ Icc a b := ⟨(not_le.mp hle).le,hb ▸ hpEnd.2.2.2⟩
      rw [heq,S.dRadius_eq hx]
      exact hBackground _ (S.cone _ hx)
  intro p hp
  refine ⟨hLower p hp,?_⟩
  have hpR : p ∈ regionIEps uIn a c Lambda eps := hdomE ▸ hp
  have hseg : ∀ t ∈ Icc p.1 p.2, (p.1,t) ∈ S.domainEps := by
    intro t ht
    rw [hdomE]
    exact ⟨hpR.1,hpR.2.1,ht.1,ht.2.trans hpR.2.2.2⟩
  have hctr : S.radiusEps (p.1,p.1) = 0 :=
    (hdE.1 (p.1,p.1) (hseg p.1 ⟨le_rfl,hpR.2.2.1⟩)).2.mpr rfl
  have hdiff : ContDiffOn ℝ 1 S.radiusEps S.domainEps :=
    S.solutionEps.2.2.2.1.of_le (by norm_num)
  have hFTC := Energy2.integral_partialV_segment S.solutionEps.2.1 hdiff
    (a := p.1) (b := p.2) (u := p.1)
    (by simpa only [uIcc_of_le hpR.2.2.1] using hseg)
  have hDiffV := contDiffOn_partialV (n := 0) hdiff S.solutionEps.2.1
  have hint : IntervalIntegrable (fun t => partialV S.domainEps S.radiusEps (p.1,t))
      MeasureTheory.volume p.1 p.2 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hpR.2.2.1]
    exact hDiffV.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hseg
  have hi := intervalIntegral.integral_mono_on hpR.2.2.1 intervalIntegrable_const hint
    (fun t ht => hLower (p.1,t) (hseg t ht))
  rw [hFTC,hctr,intervalIntegral.integral_const] at hi
  simpa [div_eq_mul_inv,smul_eq_mul] using hi

end CriticalCollapse.RiEps
