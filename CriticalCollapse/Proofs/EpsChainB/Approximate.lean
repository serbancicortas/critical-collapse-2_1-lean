module

public import CriticalCollapse.Proofs.Eps290.Approximate

@[expose] public section
namespace CriticalCollapse.EpsChainB
open Set MeasureTheory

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
  exact Eps290.regionIIEpsilonPart1Proposition_approximateSolutionWithCEps c eps Lambda uIn thetaC phiC

end CriticalCollapse.EpsChainB
