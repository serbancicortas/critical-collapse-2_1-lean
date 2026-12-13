module

public import CriticalCollapse.Proofs.RiEps.ScalarTransport
public import CriticalCollapse.Proofs.RiEps.DifferenceFields
public import CriticalCollapse.Proofs.GT03.ConstraintPropagation

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.2, TD): finite-C3 commutation
for a forced scalar equation. The third-order interchange is proved on
the actual within-domain operators. This is an auxiliary equation lemma,
not a replacement of the full numerical source-predecessor contracts. -/
theorem scalarWave_commutedU_forced
    {D : Set (ℝ × ℝ)} {r phi F : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hclosure : D ⊆ closure (interior D))
    (hr : ContDiffOn ℝ 2 r D) (hphi : ContDiffOn ℝ 3 phi D)
    (heq : ∀ q ∈ D,
      2*r q*partialU D (partialV D phi) q +
        partialU D r q*partialV D phi q + partialV D r q*partialU D phi q = F q)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    2*r p*partialV D (partialU D (partialU D phi)) p +
      partialV D r p*partialU D (partialU D phi) p =
      partialU D F p-3*partialU D r p*partialU D (partialV D phi) p -
        partialU D (partialU D r) p*partialV D phi p -
        partialU D (partialV D r) p*partialU D phi p := by
  have hphi2 : ContDiffOn ℝ 2 phi D := hphi.of_le (by norm_num)
  have hphiu : ContDiffOn ℝ 2 (partialU D phi) D :=
    contDiffOn_partialU (n := 2) (hphi.of_le (by norm_num)) hD
  have hphiv : ContDiffOn ℝ 2 (partialV D phi) D :=
    contDiffOn_partialV (n := 2) (hphi.of_le (by norm_num)) hD
  have dr := (hr.differentiableOn (by norm_num)) p hp
  have dru := differentiableWithinAt_partialU hr hD hp
  have drv := differentiableWithinAt_partialV hr hD hp
  have dpu := differentiableWithinAt_partialU hphi2 hD hp
  have dpv := differentiableWithinAt_partialV hphi2 hD hp
  have dpuv := differentiableWithinAt_partialU hphiv hD hp
  have hswap : EqOn (partialU D (partialV D phi)) (partialV D (partialU D phi)) D := by
    intro q hq
    exact partialU_partialV_comm hphi2 hD hq (hclosure hq)
  have hthird : partialU D (partialU D (partialV D phi)) p =
      partialV D (partialU D (partialU D phi)) p := by
    rw [partialU_congr hswap hp]
    exact partialU_partialV_comm hphiu hD hp (hclosure hp)
  have hzero : partialU D (fun q =>
      2*r q*partialU D (partialV D phi) q +
        partialU D r q*partialV D phi q + partialV D r q*partialU D phi q) p = partialU D F p := by
    exact partialU_congr heq hp
  have hderiv := ((((dr.hasFDerivWithinAt.const_mul 2).mul dpuv.hasFDerivWithinAt).add
    (dru.hasFDerivWithinAt.mul dpv.hasFDerivWithinAt)).add
      (drv.hasFDerivWithinAt.mul dpu.hasFDerivWithinAt))
  have hcalc := partialU_eq_of_hasFDerivWithinAt hderiv (hD p hp)
  change partialU D (fun q =>
      2*r q*partialU D (partialV D phi) q +
        partialU D r q*partialV D phi q + partialV D r q*partialU D phi q) p = _ at hcalc
  rw [hzero] at hcalc
  simp only [add_apply, smul_apply,
    smul_eq_mul] at hcalc
  change partialU D F p = 2*r p*partialU D (partialU D (partialV D phi)) p +
    partialU D (partialV D phi) p*(2*partialU D r p) +
    (partialU D r p*partialU D (partialV D phi) p +
      partialV D phi p*partialU D (partialU D r) p) +
    (partialV D r p*partialU D (partialU D phi) p +
      partialU D phi p*partialU D (partialV D r) p) at hcalc
  rw [hthird] at hcalc
  nlinarith


/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.2, D-phi): subtract the two
primitive scalar equations at the same double-null point. The source
forcing is exactly scalarDifferenceForcing; all derivative linearity is
proved for the frozen within-domain operators. -/
theorem scalarDifference_waveEquation
    {D : Set (ℝ × ℝ)} {r rE phi phiE : ℝ × ℝ → ℝ} {eps : ℝ}
    (hD : UniqueDiffOn ℝ D)
    (hr : ContDiffOn ℝ 2 r D) (hrE : ContDiffOn ℝ 2 rE D)
    (hphi : ContDiffOn ℝ 2 phi D) (hphiE : ContDiffOn ℝ 2 phiE D)
    (heq : ∀ q ∈ D, 2*r q*partialU D (partialV D phi) q+
      partialU D r q*partialV D phi q+partialV D r q*partialU D phi q = 0)
    (heqE : ∀ q ∈ D, 2*rE q*partialU D (partialV D phiE) q+
      partialU D rE q*partialV D phiE q+partialV D rE q*partialU D phiE q = 0)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    let dp := scalarDifference phi phiE eps
    2*rE p*partialU D (partialV D dp) p+
      partialU D rE p*partialV D dp p+partialV D rE p*partialU D dp p =
      scalarDifferenceForcing D r rE phi eps p := by
  let ps := fun q => (1-eps)*phi q
  have hps : ContDiffOn ℝ 2 ps D := contDiffOn_const.mul hphi
  have dps := (hps.differentiableOn (by norm_num)) p hp
  have dpe := (hphiE.differentiableOn (by norm_num)) p hp
  have dr := (hr.differentiableOn (by norm_num)) p hp
  have dre := (hrE.differentiableOn (by norm_num)) p hp
  have dp := (hphi.differentiableOn (by norm_num)) p hp
  have dpv := differentiableWithinAt_partialV hphi hD hp
  have dpev := differentiableWithinAt_partialV hphiE hD hp
  have dpsv := differentiableWithinAt_partialV hps hD hp
  have hpsv : EqOn (partialV D ps) (fun q => (1-eps)*partialV D phi q) D := by
    intro q hq
    exact GT03.partialV_const_mul (1-eps) (hD q hq)
      ((hphi.differentiableOn (by norm_num)) q hq)
  have hdeltaV : EqOn (partialV D (scalarDifference phi phiE eps))
      (fun q => partialV D phiE q-partialV D ps q) D := by
    intro q hq
    exact partialV_sub (hD q hq) ((hphiE.differentiableOn (by norm_num)) q hq)
      ((hps.differentiableOn (by norm_num)) q hq)
  have hv : partialV D (scalarDifference phi phiE eps) p =
      partialV D phiE p-(1-eps)*partialV D phi p := by
    exact (hdeltaV hp).trans (congrArg (fun x => partialV D phiE p-x) (hpsv hp))
  have hu : partialU D (scalarDifference phi phiE eps) p =
      partialU D phiE p-(1-eps)*partialU D phi p := by
    rw [show scalarDifference phi phiE eps = fun q => phiE q-ps q from rfl,
      partialU_sub (hD p hp) dpe dps,GT03.partialU_const_mul (1-eps) (hD p hp) dp]
  have huv : partialU D (partialV D (scalarDifference phi phiE eps)) p =
      partialU D (partialV D phiE) p-(1-eps)*partialU D (partialV D phi) p := by
    rw [partialU_congr hdeltaV hp,partialU_sub (hD p hp) dpev dpsv,
      partialU_congr hpsv hp,GT03.partialU_const_mul (1-eps) (hD p hp) dpv]
  have hpsuv : partialU D (partialV D ps) p = (1-eps)*partialU D (partialV D phi) p := by
    rw [partialU_congr hpsv hp,GT03.partialU_const_mul (1-eps) (hD p hp) dpv]
  dsimp only
  rw [hv,hu,huv]
  unfold scalarDifferenceForcing
  change _ = -(2*(rE p-r p)*partialU D (partialV D ps) p+
    partialU D (fun q => rE q-r q) p*partialV D ps p+
    partialV D (fun q => rE q-r q) p*partialU D ps p)
  rw [hpsuv,hpsv hp,GT03.partialU_const_mul (1-eps) (hD p hp) dp,
    partialU_sub (hD p hp) dre dr,partialV_sub (hD p hp) dre dr]
  linear_combination heqE p hp-(1-eps)*(heq p hp)

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.2, TD): the actual twice-u
scalar difference satisfies the reviewed forced centre transport equation.
No difference equation, commutation relation or fourth scalar derivative
is assumed. The missing numerical TD/TL source bounds remain separate. -/
theorem scalarDifference_secondU_equation
    {D : Set (ℝ × ℝ)} {r rE phi phiE : ℝ × ℝ → ℝ} {eps : ℝ}
    (hD : UniqueDiffOn ℝ D) (hclosure : D ⊆ closure (interior D))
    (hr : ContDiffOn ℝ 2 r D) (hrE : ContDiffOn ℝ 2 rE D)
    (hphi : ContDiffOn ℝ 3 phi D) (hphiE : ContDiffOn ℝ 3 phiE D)
    (heq : ∀ q ∈ D, 2*r q*partialU D (partialV D phi) q+
      partialU D r q*partialV D phi q+partialV D r q*partialU D phi q = 0)
    (heqE : ∀ q ∈ D, 2*rE q*partialU D (partialV D phiE) q+
      partialU D rE q*partialV D phiE q+partialV D rE q*partialU D phiE q = 0)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    let dp := scalarDifference phi phiE eps
    2*rE p*partialV D (partialU D (partialU D dp)) p+
      partialV D rE p*partialU D (partialU D dp) p =
      partialU D (scalarDifferenceForcing D r rE phi eps) p-
        3*partialU D rE p*partialU D (partialV D dp) p-
        partialU D (partialU D rE) p*partialV D dp p-
        partialU D (partialV D rE) p*partialU D dp p := by
  have hdp : ContDiffOn ℝ 3 (scalarDifference phi phiE eps) D :=
    hphiE.sub (contDiffOn_const.mul hphi)
  exact scalarWave_commutedU_forced hD hclosure hrE hdp
    (fun q hq => scalarDifference_waveEquation hD hr hrE
      (hphi.of_le (by norm_num)) (hphiE.of_le (by norm_num)) heq heqE hq) hp

end CriticalCollapse.RiEps
