module

public import CriticalCollapse.Proofs.RrChainC.ZeroOrderSourceGeometry

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set Elem NCData Rrx294 GammaCe RrChainA RrChainC

/-- Graph node STRIP2-G, STRIP2-CLOSE §§2.1–2.3. The landed RR-65-1 comparison
supplies both coefficient bounds required by the physical bootstrap.
The transport uses the background powers and the printed dispersion
errors use the perturbed powers. Both bounds use the same canonical
outgoing gamma and radius slope and a common pre-cone coefficient. -/
theorem strip2G_bootstrapApproximateData {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ}
    (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∃ A ≥ (1 : ℝ),
    ∀ c eps uIn V0 : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      0 < eps → eps ≤ 1/16 → uIn ∈ Ico (-U) 0 → uIn ≤ uEps eps → 0 ≤ V0 →
      ∀ (D : NonCollapsingInteriorData (uEps eps) eps Λ)
        (E : NonCollapsingExteriorData D (epsilonSeam c Λ eps)
          (epsilonVSeam n c Λ eps) V0),
      let t := uEps eps
      let V := epsilonVSeam n c Λ eps
      let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      let b := (cEps c eps)^2
      let m := (2*(n : ℝ)-1)*(1-eps)^2
      let gEnd := fun v => E.OmegaEpsSq (t,v)/partialV E.domainEps E.radiusEps (t,v)
      let rVEnd := fun v => partialV E.domain E.radius (t,v)
      let g := stripGammaA Λ b t gEnd
      let rv := stripDvRA Λ b t gEnd rVEnd
      IsDoubleNullSolution 2 Λ S D.OmegaSq D.radius D.phi →
      HasCenterData S (phiCenterLog c) D.OmegaSq D.radius D.phi →
      (∀ v ∈ Icc V 0, v < 0 → E.radius (t,v) = D.radius (Eiib299.chartW n (t,v))) →
      (∀ v ∈ Icc V 0, v < 0 →
        E.OmegaSq (t,v) = (2*(n : ℝ)*|v|^(2*(n : ℝ)-1)) *
          D.OmegaSq (Eiib299.chartW n (t,v))) →
      ∀ p ∈ strip2 uIn t V,
        let w := |p.1|^(c^2+2)+|p.2|^(2*(n : ℝ)-1)
        let we := |p.1|^(b+2)+|p.2|^m
        (w/A ≤ rv p ∧ rv p ≤ A*w ∧
          |p.1|^(c^2)/(A*w) ≤ g p ∧ g p ≤ A*|p.1|^(c^2)/w) ∧
        |p.1|^b/g p ≤ A*we ∧ rv p ≤ A*we := by
  obtain ⟨U0,hU0,B,hB,HB⟩ := rr651_sourceComparisons n hn Λ hΛ
  let U := min 1 U0
  let A := 1+4*B
  have hA : 1 ≤ A := by dsimp only [A]; linarith
  have hBA : B ≤ A := by dsimp only [A]; linarith
  have hB4 : 4*B ≤ A := by dsimp only [A]; linarith
  refine ⟨U,lt_min one_pos hU0,min_le_left _ _,A,hA,?_⟩
  intro c eps uIn V0 hc he he16 hu hut hV0 D E t V S b m gEnd rVEnd g rv
    hSol hCenter hr hΩ p hp w we
  have hu0 : uIn ∈ Ico (-U0) 0 := ⟨(neg_le_neg (min_le_right _ _)).trans hu.1,hu.2⟩
  have hCoef := (HB c eps uIn V0 hc he he16 hu0 hut hV0 D E hSol hCenter hr hΩ).2.2 p hp
  have hpNeg : p.1 < 0 := hp.2.1.trans_lt (uEps_neg he)
  have hpPos : 0 < |p.1| := abs_pos.mpr hpNeg.ne
  have hT : |t| ≤ |p.1| := by
    rw [abs_of_neg (uEps_neg he),abs_of_neg hpNeg]
    exact neg_le_neg hp.2.1
  have hp1 : |p.1| ≤ 1 := by
    have hU : U ≤ 1 := min_le_left _ _
    rw [abs_of_neg hpNeg]
    linarith only [hu.1,hp.1,hU]
  have hw : 0 < w := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hpPos _) (by positivity)
  have hwe : 0 ≤ we := by dsimp only [we]; positivity
  have hP := strip2Z0_sourceCoefficients hpPos hw hB (one_pos.trans_le hA) hBA hB4
    (by simpa using strip2Z0_sourcePower hn hc he he16 hT hp1 0)
    ⟨hCoef.2.2.2.2.1,hCoef.2.2.2.2.2.1⟩
    ⟨hCoef.2.2.2.2.2.2.1,hCoef.2.2.2.2.2.2.2⟩
  exact ⟨hP,hCoef.2.1.trans (mul_le_mul_of_nonneg_right hBA hwe),
    hCoef.2.2.2.1.trans (mul_le_mul_of_nonneg_right hBA hwe)⟩

end CriticalCollapse.RrChainD
