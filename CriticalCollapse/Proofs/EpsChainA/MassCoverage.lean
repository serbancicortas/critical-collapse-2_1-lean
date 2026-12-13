module

public import CriticalCollapse.Proofs.EpsChainA.FutureGeometry
public import CriticalCollapse.Proofs.EpsChainA.MassSourceAssembly

@[expose] public section
namespace CriticalCollapse.EpsChainA
open Set B0

/-- Graph node P:future-non-collapsing-proposition#hawking-mass-on-c-eps
(L2303,L2356–2357): the polynomial inverse recovers every negative label,
including labels on the overlapping cone rather than only its matching point.
This analytic intermediate uses the inherited C3 solution-data carrier;
realization from the source maximal C2 development is not asserted. -/
theorem sourceChart_inverse {n : ℕ} (hn : 1 ≤ n) {v : ℝ} (hv : v < 0) :
    GammaCe.inverseOutgoingChart n (b0Vchart n v) = v := by
  rw [GammaCe.inverseOutgoingChart_eq_b0vOfV]
  have hV := b0Vchart_neg (n := n) hv
  have hi := b0Vchart_b0vOfV hn hV
  exact le_antisymm
    ((b0Vchart_le_iff hn (b0vOfV_neg hV) hv).mp hi.le)
    ((b0Vchart_le_iff hn hv (b0vOfV_neg hV)).mp hi.symm.le)

/-- Graph node P:future-non-collapsing-proposition#hawking-mass-on-c-eps
(L2303,L2326,L2356–2357): every original-chart overlap label has the same
frozen Hawking mass and background gamma as its barred-chart representative.
Incoming differentiation uses a segment inside the source future domain;
outgoing differentiation uses the prescribed cone, including closed endpoints.
Only raw chart identities are inputs; derivative identities are proved. -/
theorem hawkingMass_on_futureOverlap
    {n : ℕ} (hn : 1 ≤ n) {a eps Lambda vC VC V0 : ℝ}
    (D : GammaCe.NonCollapsingInteriorData a eps Lambda)
    (E : GammaCe.NonCollapsingExteriorData D vC VC V0)
    (hVC : VC < 0) (hV0 : 0 < V0) (hStart : a < vC)
    (hMatch : GammaCe.inverseOutgoingChart n VC = vC)
    (hFuture : ∃ U : Set (ℝ × ℝ), IsOpen U ∧
      D.domainEps = U ∩ {p | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0})
    (hChart : ∀ p ∈ D.domainEps, vC ≤ p.2 →
      (p.1,b0Vchart n p.2) ∈ E.domainEps ∧
      E.radiusEps (p.1,b0Vchart n p.2) = D.radiusEps p ∧
      E.phiEps (p.1,b0Vchart n p.2) = D.phiEps p ∧
      E.OmegaEpsSq (p.1,b0Vchart n p.2) =
        GammaCe.outgoingJacobian n (b0Vchart n p.2)*D.OmegaEpsSq p)
    (hBackgroundChart : ∀ v ∈ Ico vC 0,
      E.radius (a,b0Vchart n v) = D.radius (a,v) ∧
      E.phi (a,b0Vchart n v) = D.phi (a,v) ∧
      E.OmegaSq (a,b0Vchart n v) =
        GammaCe.outgoingJacobian n (b0Vchart n v)*D.OmegaSq (a,v)) :
    ∀ v ∈ Ico vC 0,
      b0Vchart n v ∈ Icc VC V0 ∧
      hawkingMass Lambda D.domainEps D.OmegaEpsSq D.radiusEps (a,v) =
        hawkingMass Lambda E.domainEps E.OmegaEpsSq E.radiusEps (a,b0Vchart n v) ∧
      D.OmegaSq (a,v)/partialV D.domain D.radius (a,v) =
        E.OmegaSq (a,b0Vchart n v)/partialV E.domain E.radius (a,b0Vchart n v) := by
  have hMatchV : b0Vchart n vC = VC := by
    rw [← hMatch,GammaCe.inverseOutgoingChart_eq_b0vOfV,b0Vchart_b0vOfV hn hVC]
  intro v hv
  let V := b0Vchart n v
  have hVneg : V < 0 := b0Vchart_neg hv.2
  have hVin : V ∈ Icc VC V0 := by
    refine ⟨?_,hVneg.le.trans hV0.le⟩
    rw [← hMatchV]
    exact (b0Vchart_le_iff hn E.hvC.2 hv.2).mpr hv.1
  have hav : a < v := hStart.trans_le hv.1
  have hcone : v ∈ Ico a 0 := ⟨hav.le,hv.2⟩
  have hInv : GammaCe.inverseOutgoingChart n V = v := sourceChart_inverse hn hv.2
  have hJac : 0 < GammaCe.outgoingJacobian n V := GammaCe.outgoingJacobian_pos hn hVneg
  let W := V/2
  have hVW : V < W := by dsimp only [W]; linarith only [hVneg]
  have hW0 : W < 0 := by dsimp only [W]; linarith only [hVneg]
  have hmapV : ∀ T ∈ Icc V W, T ∈ Icc VC V0 :=
    fun T hT => ⟨hVin.1.trans hT.1,hT.2.trans hW0.le |>.trans hV0.le⟩
  have hmap : ∀ T ∈ Icc V W, GammaCe.inverseOutgoingChart n T ∈ Ico vC 0 := by
    intro T hT
    have hT0 := hT.2.trans_lt hW0
    have ht : b0vOfV n T < 0 := b0vOfV_neg hT0
    rw [GammaCe.inverseOutgoingChart_eq_b0vOfV]
    refine ⟨?_,ht⟩
    apply (b0Vchart_le_iff hn E.hvC.2 ht).mp
    rw [hMatchV,b0Vchart_b0vOfV hn hT0]
    exact (hmapV T hT).1
  have hmapD : ∀ T ∈ Icc V W, GammaCe.inverseOutgoingChart n T ∈ Ico a 0 :=
    fun T hT => ⟨hStart.le.trans (hmap T hT).1,(hmap T hT).2⟩
  have hdata : ∀ T ∈ Icc V W,
      E.radiusEps (a,T) = D.radiusEps (a,GammaCe.inverseOutgoingChart n T) := by
    intro T hT
    have hh := (hChart (a,GammaCe.inverseOutgoingChart n T)
      (D.coneEps _ (hmapD T hT)) (hmap T hT).1).2.1
    have he : b0Vchart n (GammaCe.inverseOutgoingChart n T) = T := by
      rw [GammaCe.inverseOutgoingChart_eq_b0vOfV,b0Vchart_b0vOfV hn (hT.2.trans_lt hW0)]
    rwa [he] at hh
  have hdataB : ∀ T ∈ Icc V W,
      E.radius (a,T) = D.radius (a,GammaCe.inverseOutgoingChart n T) := by
    intro T hT
    have hh := (hBackgroundChart _ (hmap T hT)).1
    have he : b0Vchart n (GammaCe.inverseOutgoingChart n T) = T := by
      rw [GammaCe.inverseOutgoingChart_eq_b0vOfV,b0Vchart_b0vOfV hn (hT.2.trans_lt hW0)]
    rwa [he] at hh
  have hdV := GammaCe.partialV_chart_change hVW
    (fun T hT => D.coneEps _ (hmapD T hT)) (fun T hT => E.coneEps _ (hmapV T hT))
    (D.solutionEps.2.2.2.1.differentiableOn (by norm_num) _ (D.coneEps _ (hmapD V ⟨le_rfl,hVW.le⟩)))
    (E.solutionEps.2.2.2.1.differentiableOn (by norm_num) _ (E.coneEps _ hVin))
    (GammaCe.inverseOutgoingChart_hasDerivAt n V) hdata
  rw [hInv] at hdV
  have hdVB := GammaCe.partialV_chart_change hVW
    (fun T hT => D.cone _ (hmapD T hT)) (fun T hT => E.cone _ (hmapV T hT))
    (D.solution.2.2.2.1.differentiableOn (by norm_num) _ (D.cone _ (hmapD V ⟨le_rfl,hVW.le⟩)))
    (E.solution.2.2.2.1.differentiableOn (by norm_num) _ (E.cone _ hVin))
    (GammaCe.inverseOutgoingChart_hasDerivAt n V) hdataB
  rw [hInv] at hdVB
  obtain ⟨b,hb,hseg⟩ := futureDomain_incomingSegment hav (D.coneEps v hcone) hFuture
  have hdU := incomingRadius_chart_change_future hb.1 hseg
    (fun t ht => (hChart (t,v) (hseg t ht) hv.1).1)
    (D.solutionEps.2.2.2.1.differentiableOn (by norm_num) _ (D.coneEps _ hcone))
    (E.solutionEps.2.2.2.1.differentiableOn (by norm_num) _ (E.coneEps _ hVin))
    (fun t ht => (hChart (t,v) (hseg t ht) hv.1).2.1)
  have hC := hChart (a,v) (D.coneEps _ hcone) hv.1
  refine ⟨hVin,?_,?_⟩
  · exact (hawkingMass_outgoingChart_invariant hJac.ne' hC.2.2.2 hC.2.1 hdU hdV).symm
  · rw [(hBackgroundChart v hv).2.2,hdVB]
    exact (mul_div_mul_left _ _ hJac.ne').symm

end CriticalCollapse.EpsChainA
