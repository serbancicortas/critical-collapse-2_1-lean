module

public import CriticalCollapse.Proofs.EpsChainA.MassCoverage
public import CriticalCollapse.Proofs.EpsChainA.C2Exterior

@[expose] public section
namespace CriticalCollapse.EpsChainA
open Set B0

/-- Graph nodes P:future-non-collapsing-proposition#du-r-epsilon-exterior
and #hawking-mass-on-c-eps (L2303,L2326,L2353–2357): the raw source charts
in the classical C2 class give both radius derivative identities, mass
covariance and both gamma identities at every negative overlap label.
All comparisons use future segments and within-cone derivatives. -/
theorem sourceChart_cone_c2
    {n : ℕ} (hn : 1 ≤ n) {a Lambda vC VC V0 : ℝ}
    {DB DE BV EV : Set (ℝ × ℝ)}
    {O r phi OE rE phiE OV rV phiV OEV rEV phiEV : ℝ × ℝ → ℝ}
    (hB : IsDoubleNullSolution 2 Lambda DB O r phi)
    (hE : IsDoubleNullSolution 2 Lambda DE OE rE phiE)
    (hBV : IsDoubleNullSolution 2 Lambda BV OV rV phiV)
    (hEV : IsDoubleNullSolution 2 Lambda EV OEV rEV phiEV)
    (hConeB : ∀ v ∈ Ico a 0, (a,v) ∈ DB)
    (hConeE : ∀ v ∈ Ico a 0, (a,v) ∈ DE)
    (hConeBV : ∀ V ∈ Icc VC V0, (a,V) ∈ BV)
    (hConeEV : ∀ V ∈ Icc VC V0, (a,V) ∈ EV)
    (hvC : vC ∈ Ico a 0) (hVC : VC < 0) (hV0 : 0 < V0) (hStart : a < vC)
    (hMatch : GammaCe.inverseOutgoingChart n VC = vC)
    (hFuture : ∃ U : Set (ℝ × ℝ), IsOpen U ∧
      DE = U ∩ {p | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0})
    (hChart : ∀ p ∈ DE, vC ≤ p.2 →
      (p.1,b0Vchart n p.2) ∈ EV ∧
      rEV (p.1,b0Vchart n p.2) = rE p ∧
      phiEV (p.1,b0Vchart n p.2) = phiE p ∧
      OEV (p.1,b0Vchart n p.2) =
        GammaCe.outgoingJacobian n (b0Vchart n p.2)*OE p)
    (hBackgroundChart : ∀ v ∈ Ico vC 0,
      rV (a,b0Vchart n v) = r (a,v) ∧
      phiV (a,b0Vchart n v) = phi (a,v) ∧
      OV (a,b0Vchart n v) = GammaCe.outgoingJacobian n (b0Vchart n v)*O (a,v)) :
    ∀ v ∈ Ico vC 0,
      b0Vchart n v ∈ Icc VC V0 ∧
      partialU EV rEV (a,b0Vchart n v) = partialU DE rE (a,v) ∧
      partialV EV rEV (a,b0Vchart n v) =
        GammaCe.outgoingJacobian n (b0Vchart n v)*partialV DE rE (a,v) ∧
      partialV BV rV (a,b0Vchart n v) =
        GammaCe.outgoingJacobian n (b0Vchart n v)*partialV DB r (a,v) ∧
      hawkingMass Lambda DE OE rE (a,v) =
        hawkingMass Lambda EV OEV rEV (a,b0Vchart n v) ∧
      O (a,v)/partialV DB r (a,v) =
        OV (a,b0Vchart n v)/partialV BV rV (a,b0Vchart n v) ∧
      OE (a,v)/partialV DE rE (a,v) =
        OEV (a,b0Vchart n v)/partialV EV rEV (a,b0Vchart n v) := by
  have hMatchV : b0Vchart n vC = VC := by
    rw [← hMatch,GammaCe.inverseOutgoingChart_eq_b0vOfV,b0Vchart_b0vOfV hn hVC]
  intro v hv
  let V := b0Vchart n v
  have hVneg : V < 0 := b0Vchart_neg hv.2
  have hVin : V ∈ Icc VC V0 := by
    refine ⟨?_,hVneg.le.trans hV0.le⟩
    rw [← hMatchV]
    exact (b0Vchart_le_iff hn hvC.2 hv.2).mpr hv.1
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
    apply (b0Vchart_le_iff hn hvC.2 ht).mp
    rw [hMatchV,b0Vchart_b0vOfV hn hT0]
    exact (hmapV T hT).1
  have hmapD : ∀ T ∈ Icc V W, GammaCe.inverseOutgoingChart n T ∈ Ico a 0 :=
    fun T hT => ⟨hStart.le.trans (hmap T hT).1,(hmap T hT).2⟩
  have hdata : ∀ T ∈ Icc V W,
      rEV (a,T) = rE (a,GammaCe.inverseOutgoingChart n T) := by
    intro T hT
    have hh := (hChart (a,GammaCe.inverseOutgoingChart n T)
      (hConeE _ (hmapD T hT)) (hmap T hT).1).2.1
    have he : b0Vchart n (GammaCe.inverseOutgoingChart n T) = T := by
      rw [GammaCe.inverseOutgoingChart_eq_b0vOfV,b0Vchart_b0vOfV hn (hT.2.trans_lt hW0)]
    rwa [he] at hh
  have hdataB : ∀ T ∈ Icc V W,
      rV (a,T) = r (a,GammaCe.inverseOutgoingChart n T) := by
    intro T hT
    have hh := (hBackgroundChart _ (hmap T hT)).1
    have he : b0Vchart n (GammaCe.inverseOutgoingChart n T) = T := by
      rw [GammaCe.inverseOutgoingChart_eq_b0vOfV,b0Vchart_b0vOfV hn (hT.2.trans_lt hW0)]
    rwa [he] at hh
  have hdV := GammaCe.partialV_chart_change hVW
    (fun T hT => hConeE _ (hmapD T hT)) (fun T hT => hConeEV _ (hmapV T hT))
    (hE.2.2.2.1.differentiableOn (by norm_num) _ (hConeE _ (hmapD V ⟨le_rfl,hVW.le⟩)))
    (hEV.2.2.2.1.differentiableOn (by norm_num) _ (hConeEV _ hVin))
    (GammaCe.inverseOutgoingChart_hasDerivAt n V) hdata
  rw [hInv] at hdV
  have hdVB := GammaCe.partialV_chart_change hVW
    (fun T hT => hConeB _ (hmapD T hT)) (fun T hT => hConeBV _ (hmapV T hT))
    (hB.2.2.2.1.differentiableOn (by norm_num) _ (hConeB _ (hmapD V ⟨le_rfl,hVW.le⟩)))
    (hBV.2.2.2.1.differentiableOn (by norm_num) _ (hConeBV _ hVin))
    (GammaCe.inverseOutgoingChart_hasDerivAt n V) hdataB
  rw [hInv] at hdVB
  obtain ⟨b,hb,hseg⟩ := futureDomain_incomingSegment hav (hConeE v hcone) hFuture
  have hdU := incomingRadius_chart_change_future hb.1 hseg
    (fun t ht => (hChart (t,v) (hseg t ht) hv.1).1)
    (hE.2.2.2.1.differentiableOn (by norm_num) _ (hConeE _ hcone))
    (hEV.2.2.2.1.differentiableOn (by norm_num) _ (hConeEV _ hVin))
    (fun t ht => (hChart (t,v) (hseg t ht) hv.1).2.1)
  have hC := hChart (a,v) (hConeE _ hcone) hv.1
  refine ⟨hVin,hdU,hdV,hdVB,?_,?_,?_⟩
  · exact (hawkingMass_outgoingChart_invariant hJac.ne' hC.2.2.2 hC.2.1 hdU hdV).symm
  · rw [(hBackgroundChart v hv).2.2,hdVB]
    exact (mul_div_mul_left _ _ hJac.ne').symm

  · rw [hC.2.2.2,hdV]
    exact (mul_div_mul_left _ _ hJac.ne').symm

end CriticalCollapse.EpsChainA
