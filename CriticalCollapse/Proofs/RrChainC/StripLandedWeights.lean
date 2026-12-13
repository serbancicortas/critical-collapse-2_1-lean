module

public import CriticalCollapse.Proofs.RrChainC.ZeroOrderSourceGeometry
public import CriticalCollapse.Proofs.RrChainA.SourceComparisons

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set Elem NCData GammaCe Rrx294 RrChainA

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.1–2.3): instantiate the
landed RR-65-1 with the prescribed outgoing data. Its background-power
comparisons supply the analytic closure, and its epsilon-power bounds
supply the printed A3 and A4 weights. The same constant works for both
comparisons and is fixed before the cone and its fields. -/
theorem strip2B_landedWeights {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∃ A ≥ (1 : ℝ),
      ∀ {c eps uIn V0 : ℝ},
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → 0 < eps → eps ≤ 1/16 →
      uIn ∈ Ico (-U) 0 → uIn ≤ uEps eps → 0 ≤ V0 →
      ∀ (D : NonCollapsingInteriorData (uEps eps) eps Λ)
        (E : NonCollapsingExteriorData D (epsilonSeam c Λ eps) (epsilonVSeam n c Λ eps) V0),
      let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ S D.OmegaSq D.radius D.phi →
      HasCenterData S (phiCenterLog c) D.OmegaSq D.radius D.phi →
      (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
        E.radius (uEps eps,V) = D.radius (Eiib299.chartW n (uEps eps,V))) →
      (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
        E.OmegaSq (uEps eps,V) = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*
          D.OmegaSq (Eiib299.chartW n (uEps eps,V))) →
      let b := (cEps c eps)^2
      let m := (2*(n : ℝ)-1)*(1-eps)^2
      let gEnd := fun V => E.OmegaEpsSq (uEps eps,V)/
        partialV E.domainEps E.radiusEps (uEps eps,V)
      let rVEnd := fun V => partialV E.domain E.radius (uEps eps,V)
      let ga := stripGammaA Λ b (uEps eps) gEnd
      let va := stripDvRA Λ b (uEps eps) gEnd rVEnd
      ∀ p ∈ strip2 uIn (uEps eps) (epsilonVSeam n c Λ eps),
        let w := |p.1|^(c^2+2)+|p.2|^(2*(n : ℝ)-1)
        w/A ≤ va p ∧ va p ≤ A*w ∧
        |p.1|^(c^2)/(A*w) ≤ ga p ∧ ga p ≤ A*|p.1|^(c^2)/w ∧
        |p.1|^b/ga p ≤ A*(|p.2|^m+|p.1|^(b+2)) ∧
        va p ≤ A*(|p.2|^m+|p.1|^(b+2)) := by
  obtain ⟨U',hU',B,hB,H⟩ := rr651_sourceComparisons n hn Λ hΛ
  let U := min 1 U'
  let A := 4*(B+1)
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hBA : B ≤ A := by dsimp [A]; linarith
  have hB4 : 4*B ≤ A := by dsimp [A]; linarith
  refine ⟨U,lt_min zero_lt_one hU',min_le_left _ _,A,hA,?_⟩
  intro c eps uIn V0 hc he he16 huIn hEnd hV0 D E S hsol hdata hradius hlapse
    b m gEnd rVEnd ga va p hp w
  have huIn' : uIn ∈ Ico (-U') 0 := by
    refine ⟨?_,huIn.2⟩
    have hle : U ≤ U' := min_le_right _ _
    linarith only [huIn.1,hle]
  have hrow := (H c eps uIn V0 hc he he16 huIn' hEnd hV0 D E
    hsol hdata hradius hlapse).2.2 p hp
  have hp0 := hp.2.1.trans_lt (uEps_neg he)
  have hp1 := abs_pos.mpr hp0.ne
  have hpU : |p.1| ≤ 1 := by
    rw [abs_of_neg hp0]
    have hle : U ≤ 1 := min_le_left _ _
    linarith only [huIn.1,hp.1,hle]
  have hTU : |uEps eps| ≤ |p.1| := by
    rw [abs_of_neg (uEps_neg he),abs_of_neg hp0]
    linarith only [hp.2.1]
  have hshift := strip2Z0_sourcePower hn hc he he16 hTU hpU 0
  simp only [add_zero] at hshift
  obtain ⟨h1,h2,h3,h4⟩ := strip2Z0_sourceCoefficients hp1
    (by positivity) hB (zero_lt_one.trans_le hA) hBA hB4 hshift
    ⟨hrow.2.2.2.2.1,hrow.2.2.2.2.2.1⟩ ⟨hrow.2.2.2.2.2.2.1,hrow.2.2.2.2.2.2.2⟩
  have hmul := mul_le_mul_of_nonneg_right hBA
    (show 0 ≤ |p.1|^(b+2)+|p.2|^m by positivity)
  refine ⟨h1,h2,h3,h4,?_,?_⟩
  · simpa only [add_comm] using (hrow.2.1.trans hmul)
  · simpa only [add_comm] using (hrow.2.2.2.1.trans hmul)

end CriticalCollapse.RrChainC
