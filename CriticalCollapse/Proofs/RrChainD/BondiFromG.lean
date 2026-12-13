module

public import CriticalCollapse.Proofs.RiiEps.StripPredecessors
public import CriticalCollapse.Proofs.Rrx294.BondiJets

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Gt36 BondiConv2 RiiEps Rrx294

/-- Graph node RR-65-5 (L.2723--2728; C4):
analytic closed-strip specialization of the proved G/Z0 conversion.
The local estimate inputs retain joint
regularity, S1, the additional lapse rows, approximate gamma comparisons,
and both zeroth-order radius errors. All six printed Bondi families are
stated directly using the actual-image one-sided sourceRadialJet carrier.
The cone threshold and coefficient precede every strip and field.
This is an analytic local-row adapter, not a complete uniform graph
predecessor export; the historical theorem name is retained. -/
theorem rr655_source_of_predecessors {n L C : ℝ} (hn : 4 ≤ n) (hC : 1 ≤ C) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∃ K > 0,
      ∀ (uIn uEnd wEnd aE : ℝ) (Omega2 r phi : ℝ × ℝ → ℝ),
      -U0 ≤ uIn → uIn < uEnd → uEnd < 0 → -1 ≤ wEnd → wEnd < 0 →
      ∀ (_hStripRows : IsDoubleNullSolution 3 L (strip uIn uEnd wEnd) Omega2 r phi ∧
        ContDiffOn ℝ 3 (fun p => Real.log (Omega2 p)) (strip uIn uEnd wEnd) ∧
        ∀ p ∈ strip uIn uEnd wEnd,
          let U := |p.1|
          let t := |p.2|
          let a := 1-1/(2*n)
          let D := strip uIn uEnd wEnd
          let d := U^(a+2)+t^(2*n-1)
          d/C ≤ partialV D r p ∧ partialV D r p ≤ C*d ∧
          U^a/(C*d) ≤ bondiGamma D Omega2 r p ∧
          bondiGamma D Omega2 r p ≤ C*U^a/d ∧
          U^a/C ≤ Omega2 p ∧ Omega2 p ≤ C*U^a ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |iteratedDerivWithin j (fun w => phi (p.1,w)) (Icc wEnd 0) p.2| ≤
              C*stripScalarWeight n U t j) ∧
          |derivWithin (fun w => Real.log (Omega2 (p.1,w))) (Icc wEnd 0) p.2| ≤
            C*(U^(a+1)+t^(n-1-n/(a+2))) ∧
          (∀ j : ℕ, 2 ≤ j → j ≤ 3 →
            |iteratedDerivWithin j (fun w => r (p.1,w)) (Icc wEnd 0) p.2| ≤
              C*stripRadiusWeight n U t j) ∧
          |iteratedDerivWithin 2 (fun w => Real.log (Omega2 (p.1,w))) (Icc wEnd 0) p.2| ≤
            C*(U^(2*a+2)+t^(n-2-n/(a+2))) ∧
          |partialU D phi p| ≤ C*U^(-(1 : ℝ)))
      (_hZeroRows : ∀ p ∈ strip uIn uEnd wEnd,
        let U := |p.1|
        let t := |p.2|
        let a := 1-1/(2*n)
        let D := strip uIn uEnd wEnd
        let d := U^(a+2)+t^(2*n-1)
        let ga := gammaApprox L aE uEnd (bondiGamma D Omega2 r) p
        d/C ≤ partialV D r p ∧ partialV D r p ≤ C*d ∧
        ga/C ≤ bondiGamma D Omega2 r p ∧ bondiGamma D Omega2 r p ≤ C*ga ∧
        U^a/(C*d) ≤ ga ∧ ga ≤ C*U^a/d ∧
        U^a/C ≤ Omega2 p ∧ Omega2 p ≤ C*U^a ∧
        |r p-U/2| ≤ C*U^(a+2) ∧ |partialU D r p+1/2| ≤ C*U^(a+1)),
      let D := strip uIn uEnd wEnd
      ∀ p ∈ D, ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |sourceRadialJet D r (bondiGamma D Omega2 r) j p| ≤
          K*(|p.1|^(-2-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ))) ∧
        |sourceRadialJet D r (bondiGammabar D r) j p| ≤
          K*(|p.1|^(-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ))) ∧
        |sourceRadialJet D r (bondiGammabar D r) 0 p| ≤ K ∧
        |sourceRadialJet D r phi j p| ≤
          K*(|p.1|^(-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ))) ∧
        |sourceRadialJet D r (partialU D phi) j p| ≤
          K*(|p.1|^(-1-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ))) ∧
        |sourceRadialJet D r (partialU D phi) 0 p| ≤ K*|p.1|^(-(1 : ℝ)) := by
  obtain ⟨U0, hU0, hU01, K, hK, hest⟩ := riiE2M_of_predecessors (L := L) hn hC
  refine ⟨U0, hU0, hU01, K, hK, ?_⟩
  intro uIn uEnd wEnd aE Omega2 r phi huIn hu huEnd hw1 hw hG hZ
  dsimp only
  intro p hp j hj1 hj3
  obtain ⟨hg, hb, hb0, hf, hN, hN0⟩ :=
    hest uIn uEnd wEnd aE Omega2 r phi huIn hu huEnd hw1 hw hG hZ p hp
  exact ⟨hg j hj1 hj3, hb j hj1 hj3, hb0, hf j hj1 hj3, hN j hj1 hj3, hN0⟩

/-- Graph node P:region-ii-epsilon-part-2-proposition#bondi-c3-estimates
(arXiv v1 L.2782--2728): all six actual-image Bondi estimates from the complete
local G/Z0 rows, using the conversion theorem. The
threshold and common coefficient precede all strips and fields. This is
an analytic local-row adapter, not a complete graph predecessor export. -/
theorem regionIIEpsilonPart2_bondiC3Estimates_source_of_predecessors {n L C : ℝ} (hn : 4 ≤ n) (hC : 1 ≤ C) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∃ K > 0,
      ∀ (uIn uEnd wEnd aE : ℝ) (Omega2 r phi : ℝ × ℝ → ℝ),
      -U0 ≤ uIn → uIn < uEnd → uEnd < 0 → -1 ≤ wEnd → wEnd < 0 →
      ∀ (_hStripRows : IsDoubleNullSolution 3 L (strip uIn uEnd wEnd) Omega2 r phi ∧
        ContDiffOn ℝ 3 (fun p => Real.log (Omega2 p)) (strip uIn uEnd wEnd) ∧
        ∀ p ∈ strip uIn uEnd wEnd,
          let U := |p.1|
          let t := |p.2|
          let a := 1-1/(2*n)
          let D := strip uIn uEnd wEnd
          let d := U^(a+2)+t^(2*n-1)
          d/C ≤ partialV D r p ∧ partialV D r p ≤ C*d ∧
          U^a/(C*d) ≤ bondiGamma D Omega2 r p ∧
          bondiGamma D Omega2 r p ≤ C*U^a/d ∧
          U^a/C ≤ Omega2 p ∧ Omega2 p ≤ C*U^a ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |iteratedDerivWithin j (fun w => phi (p.1,w)) (Icc wEnd 0) p.2| ≤
              C*stripScalarWeight n U t j) ∧
          |derivWithin (fun w => Real.log (Omega2 (p.1,w))) (Icc wEnd 0) p.2| ≤
            C*(U^(a+1)+t^(n-1-n/(a+2))) ∧
          (∀ j : ℕ, 2 ≤ j → j ≤ 3 →
            |iteratedDerivWithin j (fun w => r (p.1,w)) (Icc wEnd 0) p.2| ≤
              C*stripRadiusWeight n U t j) ∧
          |iteratedDerivWithin 2 (fun w => Real.log (Omega2 (p.1,w))) (Icc wEnd 0) p.2| ≤
            C*(U^(2*a+2)+t^(n-2-n/(a+2))) ∧
          |partialU D phi p| ≤ C*U^(-(1 : ℝ)))
      (_hZeroRows : ∀ p ∈ strip uIn uEnd wEnd,
        let U := |p.1|
        let t := |p.2|
        let a := 1-1/(2*n)
        let D := strip uIn uEnd wEnd
        let d := U^(a+2)+t^(2*n-1)
        let ga := gammaApprox L aE uEnd (bondiGamma D Omega2 r) p
        d/C ≤ partialV D r p ∧ partialV D r p ≤ C*d ∧
        ga/C ≤ bondiGamma D Omega2 r p ∧ bondiGamma D Omega2 r p ≤ C*ga ∧
        U^a/(C*d) ≤ ga ∧ ga ≤ C*U^a/d ∧
        U^a/C ≤ Omega2 p ∧ Omega2 p ≤ C*U^a ∧
        |r p-U/2| ≤ C*U^(a+2) ∧ |partialU D r p+1/2| ≤ C*U^(a+1)),
      let D := strip uIn uEnd wEnd
      ∀ p ∈ D, ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |sourceRadialJet D r (bondiGamma D Omega2 r) j p| ≤
          K*(|p.1|^(-2-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ))) ∧
        |sourceRadialJet D r (bondiGammabar D r) j p| ≤
          K*(|p.1|^(-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ))) ∧
        |sourceRadialJet D r (bondiGammabar D r) 0 p| ≤ K ∧
        |sourceRadialJet D r phi j p| ≤
          K*(|p.1|^(-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ))) ∧
        |sourceRadialJet D r (partialU D phi) j p| ≤
          K*(|p.1|^(-1-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ))) ∧
        |sourceRadialJet D r (partialU D phi) 0 p| ≤ K*|p.1|^(-(1 : ℝ)) := by
  exact rr655_source_of_predecessors hn hC

end CriticalCollapse.RrChainD
