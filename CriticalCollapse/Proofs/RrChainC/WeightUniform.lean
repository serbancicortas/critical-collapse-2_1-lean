module

public import CriticalCollapse.Proofs.RrChainC.WeightBoth
public import CriticalCollapse.Proofs.RrChainC.WeightExponents

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set Elem NCData Rrx294 RrChainA

/-- Graph node RR-64-B-W (RR-64-B §§4.1–4.3): all segment, ratio,
two-exponent kernel and corollary conclusions for the actual first strip,
with common cutoffs before epsilon, cone, fields and point. Numerical
first-order coefficient comparisons remain explicit analytic inputs;
they are not named as a fragmentary RR-64-B1 export. The sharp ratio
upper bound is derived from the actual within-domain wave equation. -/
theorem rr64bW_uniformActualSegment {n : ℕ} {Λ A : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hA : 0 < A) :
    ∃ U > 0, U ≤ 1 ∧ ∃ epsB > 0, epsB ≤ 1/16 ∧
      ∀ c eps uIn : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      0 < eps → eps ≤ epsB → -U ≤ uIn →
      let S1 := {p : ℝ × ℝ | p ∈ regionIIEps uIn (uEps eps) c Λ eps ∧
        p.2 ≤ epsilonSeam c Λ eps}
      ∀ Omega r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ S1 Omega r phi →
      (∀ p ∈ S1,
        let Xe := |p.1|^((cEps c eps)^2+2)
        let Ye := |p.2|^((cEps c eps)^2)
        (Xe+Ye)/(A*Ye) ≤ partialV S1 r p ∧
        partialV S1 r p ≤ A*(Xe+Ye)/Ye ∧
        Xe/(A*(Xe+Ye)*|p.1|^2) ≤ Omega p/partialV S1 r p ∧
        Omega p/partialV S1 r p ≤ A*Xe/((Xe+Ye)*|p.1|^2) ∧
        |p.1|/A ≤ r p ∧ r p ≤ A*|p.1|) →
      ∀ p ∈ S1,
        let b := inverseEpsilonCurve c Λ eps p.2
        let X := |p.1|^(c^2+2)
        let Y := |p.2|^(c^2)
        let Xe := |p.1|^((cEps c eps)^2+2)
        let Ye := |p.2|^((cEps c eps)^2)
        let C := 65536*|Λ| *A^6
        (∀ s ∈ Icc p.1 b,
          let Xp := |s|^(c^2+2)
          let Xpe := |s|^((cEps c eps)^2+2)
          let ratio := partialV S1 r (s,p.2)/partialV S1 r p
          let weight := ratio^2*|Λ| *(Omega (s,p.2)/partialV S1 r (s,p.2))*r (s,p.2)
          (s,p.2) ∈ S1 ∧
          (Xp+Y)/(256*A^2*(X+Y)) ≤ ratio ∧ ratio ≤ 1 ∧
          |Λ|/(65536*A^6)*((Xp+Y)*Xp/((X+Y)^2*|s|)) ≤ weight ∧
          weight ≤ C*((Xp+Y)*Xp/((X+Y)^2*|s|)) ∧
          |Λ|/(65536*A^6)*((Xpe+Ye)*Xpe/((Xe+Ye)^2*|s|)) ≤ weight ∧
          weight ≤ C*((Xpe+Ye)*Xpe/((Xe+Ye)^2*|s|)) ∧
          (Y ≤ Xp → weight ≤ 4*C*Xp^2/(X^2*|s|)) ∧
          weight ≤ C*Xp/((X+Y)*|s|)) ∧
        Y/(256*A^2*(X+Y)) ≤ partialV S1 r (b,p.2)/partialV S1 r p ∧
        partialV S1 r (b,p.2)/partialV S1 r p ≤ 1 := by
  obtain ⟨U,hU,hU1,epsB,heB,heB1,HP⟩ := rr64bW_segmentPowerComparisons hn hΛ
  refine ⟨U,hU,hU1,epsB,heB,heB1,?_⟩
  intro c eps uIn hc heps heCut huIn S1 Omega r phi hsol hfirst p hp
  have hcp := rrP_sourceParameterBounds hn hc
  have hpar := rrP_parameterShifts hcp.1 hcp.2 heps.le (heCut.trans heB1)
  have hce : cEps c eps ≠ 0 := by
    apply sq_pos_iff.mp
    linarith [hpar.2.2.2.1]
  have hu : p.1 < 0 := hp.1.2.1.trans_lt (uEps_neg heps)
  have hv : p.2 < 0 := hp.2.trans_lt (vCurveEps_neg c Λ eps _ hΛ hce (uEps_neg heps))
  obtain ⟨hb,hcurve⟩ := rr64bW_inverseCurve hΛ hce hv
  have hub : p.1 ≤ inverseEpsilonCurve c Λ eps p.2 := by
    by_contra hh
    have hlt := rr64bW_curveStrictMono hΛ hce hb.le hu.le (lt_of_not_ge hh)
    rw [hcurve] at hlt
    exact (not_lt_of_ge hp.1.2.2.1) hlt
  have hsegment : ∀ s ∈ Icc p.1 (inverseEpsilonCurve c Λ eps p.2), (s,p.2) ∈ S1 := by
    intro s hs
    exact rr64bW_segmentInStrip hΛ hce (uEps_neg heps) rfl hp.1 hp.2 hs
  have hr : ∀ s ∈ Icc p.1 (inverseEpsilonCurve c Λ eps p.2), 0 ≤ r (s,p.2) := by
    intro s hs
    exact (div_nonneg (abs_nonneg s) hA.le).trans (hfirst _ (hsegment s hs)).2.2.2.2.1
  have hUp : 0 < |p.1| := abs_pos.mpr hu.ne
  have hVp : 0 < |p.2| := abs_pos.mpr hv.ne
  have hrv : 0 < partialV S1 r p :=
    (by positivity : 0 < (|p.1|^((cEps c eps)^2+2)+|p.2|^((cEps c eps)^2))/
      (A*|p.2|^((cEps c eps)^2))).trans_le (hfirst p hp).1
  have ratioUpper := fun (s : ℝ) (hs : s ∈ Icc p.1 (inverseEpsilonCurve c Λ eps p.2)) =>
    rr64bW_radiusRatioUpper (s := s) hsol hΛ hub hsegment hr hrv hs
  have hX : 0 < |p.1|^(c^2+2) := Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _
  have hY : 0 < |p.2|^(c^2) := Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _
  have hC : 0 ≤ 65536*|Λ| *A^6 := by positivity
  have all : ∀ s ∈ Icc p.1 (inverseEpsilonCurve c Λ eps p.2),
      let Xp := |s|^(c^2+2)
      let Xpe := |s|^((cEps c eps)^2+2)
      let ratio := partialV S1 r (s,p.2)/partialV S1 r p
      let weight := ratio^2*|Λ| *(Omega (s,p.2)/partialV S1 r (s,p.2))*r (s,p.2)
      (s,p.2) ∈ S1 ∧
      (Xp+|p.2|^(c^2))/(256*A^2*(|p.1|^(c^2+2)+|p.2|^(c^2))) ≤ ratio ∧ ratio ≤ 1 ∧
      |Λ|/(65536*A^6)*((Xp+|p.2|^(c^2))*Xp/((|p.1|^(c^2+2)+|p.2|^(c^2))^2*|s|)) ≤ weight ∧
      weight ≤ (65536*|Λ| *A^6)*((Xp+|p.2|^(c^2))*Xp/((|p.1|^(c^2+2)+|p.2|^(c^2))^2*|s|)) ∧
      |Λ|/(65536*A^6)*((Xpe+|p.2|^((cEps c eps)^2))*Xpe/
        ((|p.1|^((cEps c eps)^2+2)+|p.2|^((cEps c eps)^2))^2*|s|)) ≤ weight ∧
      weight ≤ (65536*|Λ| *A^6)*((Xpe+|p.2|^((cEps c eps)^2))*Xpe/
        ((|p.1|^((cEps c eps)^2+2)+|p.2|^((cEps c eps)^2))^2*|s|)) ∧
      (|p.2|^(c^2) ≤ Xp → weight ≤ 4*(65536*|Λ| *A^6)*Xp^2/(|p.1|^(c^2+2))^2/|s|) ∧
      weight ≤ (65536*|Λ| *A^6)*Xp/((|p.1|^(c^2+2)+|p.2|^(c^2))*|s|) := by
    intro s hs
    have hs0 : s < 0 := hs.2.trans_lt hb
    have hsAbs : 0 < |s| := abs_pos.mpr hs0.ne
    have hXp := Real.rpow_pos_of_pos hsAbs (c^2+2)
    have powers := HP c eps uIn hc heps heCut huIn p hp.1 hp.2 s hs
    obtain ⟨f0,f1,g0,g1,r0,r1⟩ := hfirst _ (hsegment s hs)
    obtain ⟨q0,w0,w1,we0,we1⟩ := rr64bW_bothWeightBounds hA hX hXp hY hsAbs (abs_nonneg Λ)
      powers.2.1 powers.2.2.1 powers.2.2.2.1 powers.2.2.2.2.1
      powers.2.2.2.2.2.1 powers.2.2.2.2.2.2
      (hfirst p hp).1 (hfirst p hp).2.1 f0 f1 g0 g1 r0 r1
    have hXpX : |s|^(c^2+2) ≤ |p.1|^(c^2+2) := by
      apply Real.rpow_le_rpow hsAbs.le _ (by positivity)
      rw [abs_of_neg hs0,abs_of_neg hu]
      linarith only [hs.1]
    have wUpper : (partialV S1 r (s,p.2)/partialV S1 r p)^2*|Λ| *
        (Omega (s,p.2)/partialV S1 r (s,p.2))*r (s,p.2) ≤
        (65536*|Λ| *A^6)*(|s|^(c^2+2)+|p.2|^(c^2))*|s|^(c^2+2)/
          ((|p.1|^(c^2+2)+|p.2|^(c^2))^2*|s|) := by
      convert w1 using 1; ring
    dsimp only
    refine ⟨hsegment s hs,q0,ratioUpper s hs,w0,w1,we0,we1,?_,?_⟩
    · intro hdom
      have H := (rr64bW_dominantUpper hX hXp.le hY.le hdom hsAbs hC wUpper).2
      simpa only [div_div] using H
    · exact rr64bW_globalUpper hX hXp.le hXpX hY.le hsAbs hC wUpper
  dsimp only
  refine ⟨?_,?_,ratioUpper _ ⟨hub,le_rfl⟩⟩
  · intro s hs
    have H := all s hs
    dsimp only at H ⊢
    simpa only [div_div] using H
  · apply le_trans _ (all _ ⟨hub,le_rfl⟩).2.1
    exact div_le_div_of_nonneg_right
      (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)) (by positivity)

end CriticalCollapse.RrChainC
