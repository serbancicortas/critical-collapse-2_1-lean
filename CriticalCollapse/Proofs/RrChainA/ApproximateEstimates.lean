module

public import CriticalCollapse.Proofs.RrChainA.ApproximateSource
public import CriticalCollapse.Proofs.RrChainA.ApproximateWeights
public import CriticalCollapse.Proofs.RrChainA.CurveInclusions
public import CriticalCollapse.Proofs.RrChainA.TableActual

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Elem NCData Rrx294 GammaCe

/-- Graph node RR-P, P5/P6 and the approximate-strip node
(P63-65-RERUNS L131–159; arXiv v1 L.2703–2725): the actual exterior overlap
point implies the epsilon V-seam lies in the closed unit interval. -/
theorem rrP_actualVSeamUnit {n : ℕ} {eps c Λ V0 : ℝ}
    (D : NonCollapsingInteriorData (uEps eps) eps Λ)
    (E : NonCollapsingExteriorData D (epsilonSeam c Λ eps)
      (epsilonVSeam n c Λ eps) V0) (heps : 0 < eps) :
    epsilonVSeam n c Λ eps < 0 ∧ |epsilonVSeam n c Λ eps| ≤ 1 := by
  have hseam : 0 < |epsilonSeam c Λ eps| := abs_pos.mpr E.hvC.2.ne
  have hseam1 : |epsilonSeam c Λ eps| ≤ 1 := by
    have hu1 : |uEps eps| ≤ 1 := by
      rw [abs_uEps]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (neg_nonpos.mpr (one_div_pos.mpr heps).le)
    rw [abs_of_neg E.hvC.2,abs_of_neg (uEps_neg heps)] at *
    linarith [E.hvC.1]
  have hp : 0 < |epsilonSeam c Λ eps|^(1/(2*(n : ℝ))) :=
    Real.rpow_pos_of_pos hseam _
  refine ⟨neg_neg_of_pos hp,?_⟩
  rw [epsilonVSeam,abs_neg,abs_of_pos hp]
  exact Real.rpow_le_one hseam.le hseam1 (by positivity)

/-- Graph node P:region-ii-epsilon-part-2-proposition#approximate-solution-strip
(arXiv v1 L.2722–2725): all four bulk geometric comparisons on the literal
epsilon strip, for the actual prescribed outgoing fields. The common
coefficient is explicit and uniform in epsilon and cone choice whenever
the two background coefficient inputs are. No approximate-field estimate
or perturbed outgoing comparison is assumed. Full C0 predecessor and
admissibility assembly remains a distinct root obligation. -/
theorem approximateSolutionStrip_actualBulkWeights {n : ℕ}
    {eps c Λ uIn V0 A : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)))
    (D : NonCollapsingInteriorData (uEps eps) eps Λ)
    (E : NonCollapsingExteriorData D (epsilonSeam c Λ eps)
      (epsilonVSeam n c Λ eps) V0)
    (heps : 0 < eps) (heps1 : eps ≤ 1/16) (hV0 : 0 ≤ V0) (hA : 1 ≤ A)
    (hGammaWeight : ∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0,
      A⁻¹*(|uEps eps|^(c^2+2)+|V|^(2*(n : ℝ)-1)) ≤
        2*|uEps eps|^(c^2)/(E.OmegaSq (uEps eps,V)/partialV E.domain E.radius (uEps eps,V)) ∧
      2*|uEps eps|^(c^2)/(E.OmegaSq (uEps eps,V)/partialV E.domain E.radius (uEps eps,V)) ≤
        2*A*(|uEps eps|^(c^2+2)+|V|^(2*(n : ℝ)-1)))
    (hRadiusWeight : ∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0,
      A⁻¹*(|uEps eps|^(c^2+2)+|V|^(2*(n : ℝ)-1)) ≤
        partialV E.domain E.radius (uEps eps,V) ∧
      partialV E.domain E.radius (uEps eps,V) ≤
        A*(|uEps eps|^(c^2+2)+|V|^(2*(n : ℝ)-1))) :
    let a := (cEps c eps)^2
    let m := (2*(n : ℝ)-1)*(1-eps)^2
    let C := 4096*A^2
    let gEnd := fun V => E.OmegaEpsSq (uEps eps,V)/
      partialV E.domainEps E.radiusEps (uEps eps,V)
    let rVEnd := fun V => partialV E.domain E.radius (uEps eps,V)
    ∀ p ∈ strip2 uIn (uEps eps) (epsilonVSeam n c Λ eps),
      min (|Λ|/12) C⁻¹*(|p.1|^(a+2)+|p.2|^m) ≤
        |p.1|^a/stripGammaA Λ a (uEps eps) gEnd p ∧
      |p.1|^a/stripGammaA Λ a (uEps eps) gEnd p ≤
        max (|Λ|/11) C*(|p.1|^(a+2)+|p.2|^m) ∧
      C⁻¹*(|p.1|^a/stripGammaA Λ a (uEps eps) gEnd p) ≤
        stripDvRA Λ a (uEps eps) gEnd rVEnd p ∧
      stripDvRA Λ a (uEps eps) gEnd rVEnd p ≤
        C*(|p.1|^a/stripGammaA Λ a (uEps eps) gEnd p) := by
  intro a m C gEnd rVEnd p hp
  have hcB := rrP_sourceParameterBounds hn hc
  have hparam := rrP_parameterShifts hcB.1 hcB.2 heps.le heps1
  have ha0 : (3/4 : ℝ) ≤ a := hparam.2.2.2.1.le
  have ha1 : a ≤ 1 := hparam.2.2.2.2.1.trans hcB.2.le
  have hV := (rrP_actualVSeamUnit D E heps).2
  have HW := approximateSolutionStrip_actualOutgoingWeights (by omega : 1 ≤ n) hcB.2.le
    D E heps heps1 hV0 hV hA hGammaWeight hRadiusWeight
  have hv : p.2 ∈ Icc (epsilonVSeam n c Λ eps) 0 := ⟨hp.2.2.1,hp.2.2.2⟩
  have hgp : 0 < gEnd p.2 := by
    apply div_pos (E.solutionEps.2.2.2.2.2.1 _ (E.coneEps _ ⟨hv.1,hv.2.trans hV0⟩))
    rw [E.dRadius_eq ⟨hv.1,hv.2.trans hV0⟩]
    exact E.dRadius_pos _ ⟨hv.1,hv.2.trans hV0⟩
  have H := approximateSolutionStrip_weightComparison (rVEnd := rVEnd)
    hΛ ha0 ha1 hp.2.1 (uEps_neg heps)
    hgp (Real.rpow_nonneg (abs_nonneg p.2) m) (show 0 < C by dsimp [C]; positivity)
    (HW p.2 hv).1 (HW p.2 hv).2.1 (HW p.2 hv).2.2.1 (HW p.2 hv).2.2.2
  rw [approximateSolutionStrip_normalizedGamma hp.2.1 (uEps_neg heps)]
  exact H

end CriticalCollapse.RrChainA
