module

public import CriticalCollapse.Proofs.RiiEps.StripBondi

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set Gt36 BondiConv2

/-- Graph node RIIE2-M (L.2723–2728; review C4): complete conditional
predecessor interface. G includes REG, both sides of all three G0 comparisons,
G1/S1, G2–G4 and both additional lapse rows. Z0 includes every coefficient
comparison and both radius errors, including the comparison with the explicit
approximate gamma. All clauses are retained even when the proof needs only
one projection. The chart is constructed, and the six conclusions use the
actual one-sided radial domain. The constants and cone threshold precede all
strips and fields; the predecessor constant C is fixed with eta first. -/
theorem riiE2M_of_predecessors {n L C : ℝ} (hn : 4 ≤ n) (hC : 1 ≤ C) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∃ K > 0,
      ∀ (uIn uEnd wEnd aE : ℝ) (Omega2 r phi : ℝ × ℝ → ℝ),
      -U0 ≤ uIn → uIn < uEnd → uEnd < 0 → -1 ≤ wEnd → wEnd < 0 →
      ∀ (hSTRIP2G : IsDoubleNullSolution 3 L (strip uIn uEnd wEnd) Omega2 r phi ∧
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
      (hSTRIP2Z0 : ∀ p ∈ strip uIn uEnd wEnd,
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
      let inv := Function.invFunOn (bondiMap r) D
      let Phi := phi ∘ inv
      let gamma := bondiGamma D Omega2 r ∘ inv
      let bar := bondiGammabar D r ∘ inv
      let N := partialU D phi ∘ inv
      ∀ p ∈ D, let J := fixedUSlice (bondiMap r '' D) p.1
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |iteratedDerivWithin j (fun rho => gamma (p.1,rho)) J (r p)| ≤
            K*(|p.1|^(-2-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ)))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |iteratedDerivWithin j (fun rho => bar (p.1,rho)) J (r p)| ≤
            K*(|p.1|^(-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ)))) ∧
        |bar (p.1,r p)| ≤ K ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |iteratedDerivWithin j (fun rho => Phi (p.1,rho)) J (r p)| ≤
            K*(|p.1|^(-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ)))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |iteratedDerivWithin j (fun rho => N (p.1,rho)) J (r p)| ≤
            K*(|p.1|^(-1-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ)))) ∧
        |N (p.1,r p)| ≤ K*|p.1|^(-(1 : ℝ)) := by
  obtain ⟨K,hK,hest⟩ := strip_bondi_estimates (L := L) hC
  let U0 := min 1 (1/(8*C))
  have hc : 0 < C := by linarith
  have hu0 : 0 < U0 := by dsimp [U0]; positivity
  refine ⟨U0,hu0,min_le_left _ _,K,hK,?_⟩
  intro uIn uEnd wEnd aE Omega2 r phi huIn hu huEnd hw1 hw hSTRIP2G hSTRIP2Z0
  have hInneg : uIn < 0 := hu.trans huEnd
  have hIn : |uIn| ≤ U0 := by rw [abs_of_neg hInneg]; linarith
  have hIn1 := hIn.trans (min_le_left (1 : ℝ) (1/(8*C)))
  have hsmall : C*|uIn| ≤ (1/8 : ℝ) := by
    have hh := hIn.trans (min_le_right (1 : ℝ) (1/(8*C)))
    have hm := mul_le_mul_of_nonneg_left hh hc.le
    have he : C*(1/(8*C)) = (1/8 : ℝ) := by field_simp
    rwa [he] at hm
  apply hest n uIn uEnd wEnd Omega2 r phi hn hu huEnd hw1 hw hIn1 hsmall hSTRIP2G.1
  · intro p hp
    have hg := hSTRIP2G.2.2 p hp
    dsimp only at hg
    have hpU : 0 < |p.1| := abs_pos.mpr (hp.1.2.trans_lt huEnd).ne
    have hD : 0 < |p.1|^(1-1/(2*n)+2)+|p.2|^(2*n-1) := by positivity
    have hgp : 0 < bondiGamma (strip uIn uEnd wEnd) Omega2 r p :=
      (div_pos (Real.rpow_pos_of_pos hpU _) (mul_pos hc hD)).trans_le hg.2.2.1
    have ha : 1-1/(2*n)+2 = 3-1/(2*n) := by ring
    refine ⟨by simpa only [ha] using hg.1,?_,hg.2.2.2.2.2.2.1,
      hg.2.2.2.2.2.2.2.2.1,hg.2.2.2.2.2.2.2.2.2.2⟩
    rw [abs_of_pos hgp]
    simpa only [ha] using hg.2.2.2.1
  · intro p hp
    have hz := hSTRIP2Z0 p hp
    dsimp only at hz
    have ha : 1-1/(2*n)+2 = 3-1/(2*n) := by ring
    have hb : 1-1/(2*n)+1 = 2-1/(2*n) := by ring
    exact ⟨by simpa only [ha] using hz.2.2.2.2.2.2.2.2.1,
      by simpa only [hb] using hz.2.2.2.2.2.2.2.2.2⟩

end CriticalCollapse.RiiEps
