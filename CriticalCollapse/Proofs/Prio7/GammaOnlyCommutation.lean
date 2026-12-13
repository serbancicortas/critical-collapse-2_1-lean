module

public import CriticalCollapse.Proofs.Prio7.RadiusCommuted
public import CriticalCollapse.Proofs.Prio7.OriginalRangeDelta

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull RiEps NCData GammaCe

/-- Graph node RR-F1-D (RR-F1-DOWNSTREAM, section 2.4): the outgoing
derivative of b is the exact radius-only expression used by the commuted
delta system. The denominator is the outgoing chart Jacobian, not r. -/
theorem rrF1D_relativeRadiusV {D : Set (ℝ × ℝ)} {r rE : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D)
    (he : ContDiffOn ℝ 2 rE D) {p : ℝ × ℝ} (hp : p ∈ D)
    (hv : partialV D r p ≠ 0) :
    partialV D (relativeRadiusV D r rE) p =
      (partialV D (partialV D (radiusDifference r rE)) p-
        relativeRadiusV D r rE p*partialV D (partialV D r) p)/
          partialV D r p := by
  have hdr : ContDiffOn ℝ 2 (radiusDifference r rE) D := he.sub hr
  have ddr := differentiableWithinAt_partialV hdr hD hp
  have dr := differentiableWithinAt_partialV hr hD hp
  change partialV D (fun q => partialV D (radiusDifference r rE) q/
    partialV D r q) p = _
  rw [Cont180.partialV_div' (hD p hp) hv ddr dr]
  dsimp only [relativeRadiusV]
  field_simp

/-- Graph node RR-F1-D (RR-F1-DOWNSTREAM, section 2.4): every factor
in the differentiated radius source is gamma or a radius jet. Replacing
the lapse by its defining gamma identity is justified as an equality on
the full domain before differentiating within that domain. -/
theorem rrF1D_gammaProductDerivative {D : Set (ℝ × ℝ)}
    {O r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hO : ContDiffOn ℝ 1 O D)
    (hr : ContDiffOn ℝ 2 r D)
    (hv : ∀ q ∈ D, partialV D r q ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    let g := fun q => O q/partialV D r q
    partialV D (fun q => O q*r q) p =
      partialV D g p*r p*partialV D r p+
      g p*(partialV D r p)^2+
      g p*r p*partialV D (partialV D r) p := by
  intro g
  have dO := hO.differentiableOn (by norm_num) p hp
  have dr := hr.differentiableOn (by norm_num) p hp
  have drv := differentiableWithinAt_partialV hr hD hp
  have dg := Cont180.dwa_div dO drv (hv p hp)
  change DifferentiableWithinAt ℝ g D p at dg
  have heq : EqOn (fun q => O q*r q)
      (fun q => g q*r q*partialV D r q) D := by
    intro q hq
    dsimp only [g]
    field_simp [hv q hq]
  rw [partialV_congr heq hp,
    partialV_mul (f := fun q => g q*r q) (g := partialV D r)
      (hD p hp) (dg.mul dr) drv,
    partialV_mul (f := g) (g := r) (hD p hp) dg dr]
  ring

/-- Graph node RR-F1-D (RR-F1-DOWNSTREAM, section 2.4): the full
outgoing commutation of D-r has a gamma-only right hand side, including
at regular centres. No lapse jet, anomaly estimate or division by r is
present in this form. The field equations supply the third radius jet. -/
theorem rrF1D_commutedRadiusGammaOnly {D : Set (ℝ × ℝ)}
    {O r phi OE rE phiE : ℝ × ℝ → ℝ} {L : ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    (he : IsDoubleNullSolution 3 L D OE rE phiE)
    (hv : ∀ q ∈ D, partialV D r q ≠ 0)
    (hve : ∀ q ∈ D, partialV D rE q ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D)) :
    let g := fun q => O q/partialV D r q
    let ge := fun q => OE q/partialV D rE q
    partialU D (partialV D (partialV D (radiusDifference r rE))) p =
      (L/2)*((partialV D ge p*rE p*partialV D rE p+
        ge p*(partialV D rE p)^2+
        ge p*rE p*partialV D (partialV D rE) p)-
        (partialV D g p*r p*partialV D r p+
        g p*(partialV D r p)^2+
        g p*r p*partialV D (partialV D r) p)) := by
  intro g ge
  rw [rr63Dc2_outgoingRadiusCommuted hs he hp hpi,
    partialV_sub (f := fun q => OE q*rE q) (g := fun q => O q*r q) (hs.2.1 p hp)
      ((he.2.2.1.differentiableOn (by norm_num) p hp).mul
        (he.2.2.2.1.differentiableOn (by norm_num) p hp))
      ((hs.2.2.1.differentiableOn (by norm_num) p hp).mul
        (hs.2.2.2.1.differentiableOn (by norm_num) p hp)),
    rrF1D_gammaProductDerivative hs.2.1 (he.2.2.1.of_le (by norm_num))
      (he.2.2.2.1.of_le (by norm_num)) hve hp,
    rrF1D_gammaProductDerivative hs.2.1 (hs.2.2.1.of_le (by norm_num))
      (hs.2.2.2.1.of_le (by norm_num)) hv hp]

/-- Graph node RR-F1-D (RR-F1-DOWNSTREAM, section 2.4): prescribed
cone data imply zero scalar/radius differences, zero outgoing first jets,
and zero delta-log-gamma on the entire closed cone. No tilde-lapse datum
or anomaly cancellation is assumed. -/
theorem rrF1D_zeroConeData {a b eps L : ℝ}
    (S : NonCollapsingSolutionData a b eps L)
    (hsub : S.domainEps ⊆ S.domain) :
    let D := S.domainEps
    let g := fun q => S.OmegaSq q/partialV D S.radius q
    let ge := fun q => S.OmegaEpsSq q/partialV D S.radiusEps q
    let dp := scalarDifference S.phi S.phiEps eps
    let dr := radiusDifference S.radius S.radiusEps
    let dl := logarithmicGammaDifference g ge eps
    ∀ v ∈ Icc a b,
      dp (a,v) = 0 ∧ partialV D dp (a,v) = 0 ∧
      dr (a,v) = 0 ∧ partialV D dr (a,v) = 0 ∧ dl (a,v) = 0 := by
  intro D g ge dp dr dl v hv
  have hp := S.coneEps v hv
  have hd := S.solutionEps.2.1 (a,v) hp
  have dphi := S.solution.2.2.2.2.1.differentiableOn (by norm_num) (a,v)
    (hsub hp)
  have drB := S.solution.2.2.2.1.differentiableOn (by norm_num) (a,v)
    (hsub hp)
  have hphi : partialV D S.phi (a,v) = partialV S.domain S.phi (a,v) :=
    Model2.partialV_subset hsub S.solutionEps.2.1 hp dphi
  have hr : partialV D S.radius (a,v) = partialV S.domain S.radius (a,v) :=
    Model2.partialV_subset hsub S.solutionEps.2.1 hp drB
  have hdphi : partialV D dp (a,v) = 0 := by
    change partialV D (fun q => S.phiEps q-(1-eps)*S.phi q) (a,v) = 0
    rw [partialV_sub hd
      (S.solutionEps.2.2.2.2.1.differentiableOn (by norm_num) (a,v) hp)
      ((dphi.mono hsub).const_mul _),
      GT03.partialV_const_mul _ hd (dphi.mono hsub),hphi,S.dPhi_eq hv]
    ring
  have hdr : partialV D dr (a,v) = 0 := by
    change partialV D (fun q => S.radiusEps q-S.radius q) (a,v) = 0
    rw [partialV_sub hd
      (S.solutionEps.2.2.2.1.differentiableOn (by norm_num) (a,v) hp)
      (drB.mono hsub),hr,S.dRadius_eq hv,sub_self]
  refine ⟨by dsimp [dp,scalarDifference]; rw [S.scalar_data v hv]; ring,
    hdphi,by dsimp [dr,radiusDifference]; rw [S.radius_data v hv]; ring,hdr,?_⟩
  have hg := gammaFormulaOnCEps_of_solutionData S hv
  dsimp only [dl,logarithmicGammaDifference,g,ge]
  rw [hr,hg]
  ring

end CriticalCollapse.Prio7
