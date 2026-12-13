module

public import CriticalCollapse.Proofs.Rii295.ScalarApprox
public import CriticalCollapse.Proofs.Rii295.ApproximateSystem
public import CriticalCollapse.Proofs.NCData.Regions
public import CriticalCollapse.Proofs.NCData.DifferenceOperators

@[expose] public section
namespace CriticalCollapse.Eps290
open Set MeasureTheory

/-- Graph node P:region-ii-epsilon-part-1-proposition#approximate-solution-with-c-eps
(source L2565): the standard and epsilon curve formulas coincide identically. -/
theorem vCurveEps_eq_vCurve (c Lambda eps : ℝ) :
    NCData.vCurveEps c Lambda eps = vCurve (NCData.cEps c eps) Lambda := by
  funext u
  simp only [NCData.vCurveEps, vCurve, neg_mul]
  rfl

/-- Graph node P:region-ii-epsilon-part-1-proposition#approximate-solution-with-c-eps
(source L2565, formulas L1338–1357, L1373–1375, L1404–1406, L1427–1433):
the four approximate quantities at the real parameter c_eps, on the source
Region II carrier. The curve traces are arguments, so this construction also
applies to the nonzero outgoing data in Section 6. -/
theorem regionIIEpsilonPart1Proposition_approximateSolutionWithCEps
    (c eps Lambda uIn : ℝ) (thetaC phiC : ℝ → ℝ) :
    let ce := NCData.cEps c eps
    NCData.alphaEps c eps = alphaC ce ∧ NCData.zEps c eps = zC ce ∧
    (∀ p : Rii295.RegionPoint ce Lambda uIn,
      Rii295.rA ce Lambda uIn p = -p.val.1 / 2 ∧
      Rii295.dvRA ce Lambda uIn p =
        1 / 2 + 1 / 2 * (4 : ℝ) ^ (-2 * ce ^ 2 - 1 / 2) *
          (|Lambda| / (ce ^ 2 + 2)) * |p.val.2| ^ (-ce ^ 2) * |p.val.1| ^ (ce ^ 2 + 2) ∧
      Rii295.gammaA ce Lambda uIn p =
        ((4 : ℝ) ^ (2 * ce ^ 2 - 1 / 2) * (|p.val.2| ^ (ce ^ 2) / |p.val.1| ^ (ce ^ 2)) *
          Real.exp ((|uCurve ce Lambda p.val.2| ^ (2 - NCData.alphaEps c eps) -
            |p.val.1| ^ (2 - NCData.alphaEps c eps)) / (2 - NCData.alphaEps c eps)) -
          |Lambda| / 4 * (∫ u' in uCurve ce Lambda p.val.2..p.val.1,
            |u'| ^ (ce ^ 2 + 1) / |p.val.1| ^ (ce ^ 2) *
              Real.exp ((|u'| ^ (2 - NCData.alphaEps c eps) -
                |p.val.1| ^ (2 - NCData.alphaEps c eps)) / (2 - NCData.alphaEps c eps))))⁻¹ ∧
      Rii295.phiA ce Lambda uIn thetaC phiC p =
        phiC p.val.1 + ∫ v' in NCData.vCurveEps c Lambda eps p.val.1..p.val.2,
          (thetaC v' * Real.exp (∫ u' in uCurve ce Lambda v'..p.val.1,
            |Lambda| / 4 * |u'| * CriticalCollapse.gammaA ce Lambda (u', v'))) *
          CriticalCollapse.dvRA ce Lambda (p.val.1, v') / Real.sqrt (-p.val.1 / 2)) := by
  refine ⟨rfl, rfl, fun p => ⟨rfl, rfl, rfl, ?_⟩⟩
  rw [vCurveEps_eq_vCurve]
  rfl

/-- Graph node P:region-ii-epsilon-part-1-proposition#approximate-solution-with-c-eps
(source L2565): every negative-v point of the epsilon region lies in the
landed approximate solution's source carrier. -/
theorem regionIIEps_mem_regionII {c Lambda eps uIn a : ℝ} (ha : a < 0)
    {p : ℝ × ℝ} (hp : p ∈ NCData.regionIIEps uIn a c Lambda eps) (hv : p.2 < 0) :
    p ∈ regionII (NCData.cEps c eps) Lambda uIn := by
  refine ⟨hp.1, hp.2.1.trans_lt ha, ?_, hv⟩
  change vCurve (NCData.cEps c eps) Lambda p.1 ≤ p.2
  rw [← vCurveEps_eq_vCurve]
  exact hp.2.2.1

/-- Graph node P:region-ii-epsilon-part-1-proposition#approximate-solution-with-c-eps
(source L2565, L2567): the real n_eps agrees with the previously landed
coordinate exponent; no integrality condition is introduced. -/
theorem nEps_eq_realParameter {n : ℕ} {c : ℝ}
    (hcn : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) (eps : ℝ) :
    NCData.nEps n eps = 1 / (2 * (1 - (NCData.cEps c eps) ^ 2)) := by
  simp only [NCData.nEps, NCData.cEps, mul_pow, hcn]

/-- Graph node P:region-ii-epsilon-part-1-proposition#approximate-solution-with-c-eps
(source L2565): the perturbed parameter remains real, positive, and below
one, throughout a uniform epsilon interval. -/
theorem cEps_parameterRange {c eps : ℝ} (hc : 0 < c) (hc1 : c ^ 2 < 1)
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1 / 2) :
    c / 2 ≤ NCData.cEps c eps ∧ NCData.cEps c eps ≤ c ∧
    0 < NCData.cEps c eps ∧ (NCData.cEps c eps)^2 < 1 := by
  have hlo : c / 2 ≤ NCData.cEps c eps := by dsimp [NCData.cEps]; nlinarith
  have hhi : NCData.cEps c eps ≤ c := by dsimp [NCData.cEps]; nlinarith
  have hp : 0 < NCData.cEps c eps := lt_of_lt_of_le (by linarith) hlo
  exact ⟨hlo, hhi, hp, lt_of_le_of_lt (sq_le_sq₀ hp.le hc.le |>.2 hhi) hc1⟩

/-- Graph node P:region-ii-epsilon-part-1-proposition#approximate-solution-with-c-eps
(source L2565, L1427–1438): the approximate scalar transport and its
within-domain outgoing derivative are valid for real c_eps. These trace
regularity premises are precisely the inputs of the source construction. -/
theorem approximateSolutionWithCEps_scalarRegular
    {c eps Lambda uIn : ℝ} (hc : 0 < c) (hc1 : c ^ 2 < 1)
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1 / 2) (hLambda : Lambda < 0) (huIn : uIn < 0)
    (thetaC phiC : ℝ → ℝ)
    (htheta : ContDiffOn ℝ 1 thetaC (Ico (NCData.vCurveEps c Lambda eps uIn) 0))
    (hphi : ContDiffOn ℝ 1 phiC (Ico uIn 0)) :
    let ce := NCData.cEps c eps
    let R := regionII ce Lambda uIn
    ContDiffOn ℝ 1 (CriticalCollapse.thetaA ce Lambda thetaC) R ∧
    (∀ p ∈ R, p.2 = NCData.vCurveEps c Lambda eps p.1 →
      CriticalCollapse.thetaA ce Lambda thetaC p = thetaC p.2) ∧
    (∀ p ∈ R, partialU R (CriticalCollapse.thetaA ce Lambda thetaC) p =
      -(Lambda / 2) * (-p.1 / 2) * CriticalCollapse.gammaA ce Lambda p *
        CriticalCollapse.thetaA ce Lambda thetaC p) ∧
    ContDiffOn ℝ 1 (CriticalCollapse.phiA ce Lambda thetaC phiC) R ∧
    (∀ p ∈ R, partialV R (CriticalCollapse.phiA ce Lambda thetaC phiC) p =
      CriticalCollapse.thetaA ce Lambda thetaC p * CriticalCollapse.dvRA ce Lambda p /
        Real.sqrt (-p.1 / 2)) := by
  rw [vCurveEps_eq_vCurve] at htheta
  obtain ⟨_, _, hce, hce1⟩ := cEps_parameterRange hc hc1 he0 he1
  obtain ⟨h1, h2, h3⟩ := Rii295.thetaA_contDiffOn_and_transport_arbitraryC hce hce1 hLambda
    thetaC htheta
  obtain ⟨h4, h5⟩ := Rii295.phiA_contDiffOn_and_partialV_arbitraryC hce hce1 hLambda
    huIn thetaC phiC htheta hphi
  simpa only [vCurveEps_eq_vCurve] using ⟨h1, h2, h3, h4, fun p hp => h5 p hp⟩

end CriticalCollapse.Eps290
