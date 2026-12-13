module

public import CriticalCollapse.Proofs.CovRootB.EpsilonAssembly

@[expose] public section
namespace CriticalCollapse.CovRootB
open Set

/-- Graph node COV-EPS (COVERING L.185–200; BN-DEF, graph revision A11).
The complete BN-DEF conclusion identifies the seven-term minimum, its
positivity, both induced data identities and every inherited per-cone cutoff.
Here `sourceCutoffs` is the set of the regional, BD, P66, epsilon_in(U),
background-margin, strip-width, old-valid and strict BN-10 cutoffs in BN-DEF.
The maps `xi` and `inverseF` are the BN-10 and background inverse radial maps.
All seven thresholds use their actual source formulas; UF is the landed
R1F-U constant, fixed independently of epsilon.
The proof projects the complete definition; it assumes no positivity-only
BN-05 or MG-APP premise and does not leave the negative datum arbitrary. -/
theorem covEps_fullSource_of_inputs
    {Λ c kappa Vsharp Vflat Cd Cc eta epsFam epsStar epsMG rhoStar rIn u : ℝ}
    (hΛ : Λ < 0) (hc₁ : 3 / 4 ≤ c^2) (hc₂ : c^2 < 1)
    (negativeDatum : ℝ → ℝ → ℝ) (phiZero : ℝ → ℝ)
    (scalar : ℝ → ℝ × ℝ → ℝ) (backgroundScalar : ℝ × ℝ → ℝ)
    (xi : ℝ → ℝ → ℝ) (inverseF : ℝ → ℝ) (sourceCutoffs : Set ℝ)
    (hBN_DEF :
      epsFam = epsilon (Elem.eps1 u)
        (kappa * Vsharp * |u| ^ (2 * eta) / (16 * Cd))
        (kappa * Vflat * |u| ^ eta / (8 * Cc)) epsStar epsMG
        (1 / Real.logb 2 (1 / R1fu287.r1fU_UF Λ hΛ c hc₁ hc₂)) ∧ 0 < epsFam ∧
      (∀ lam ∈ Ioo (-epsFam) 0, ∀ rho ∈ Icc 0 rIn,
        negativeDatum (-lam) rho = scalar (-lam) (u, xi (-lam) rho)) ∧
      (∀ rho ∈ Icc 0 rIn, phiZero rho = backgroundScalar (u, inverseF (2 * rho))) ∧
      ∀ cutoff ∈ sourceCutoffs, epsFam ≤ cutoff) :
    let e := epsilon (Elem.eps1 u)
      (kappa * Vsharp * |u| ^ (2 * eta) / (16 * Cd))
      (kappa * Vflat * |u| ^ eta / (8 * Cc)) epsStar epsMG
      (1 / Real.logb 2 (1 / R1fu287.r1fU_UF Λ hΛ c hc₁ hc₂))
    0 < e ∧ e ≤ 1 / 2 ∧ e ≤ Elem.eps1 u ∧
    e ≤ kappa * Vsharp * |u| ^ (2 * eta) / (16 * Cd) ∧
    e ≤ kappa * Vflat * |u| ^ eta / (8 * Cc) ∧
    e ≤ epsStar ∧ e ≤ epsMG ∧ e ≤ (1 / Real.logb 2 (1 / R1fu287.r1fU_UF Λ hΛ c hc₁ hc₂)) ∧
    (∀ lam ∈ Ioo (-e) 0, ∀ rho ∈ Icc 0 rIn,
      family negativeDatum phiZero rhoStar lam rho = scalar (-lam) (u, xi (-lam) rho)) ∧
    (∀ rho ∈ Icc 0 rIn,
      family negativeDatum phiZero rhoStar 0 rho = backgroundScalar (u, inverseF (2 * rho))) ∧
    (∀ lam : ℝ, 0 ≤ lam → family negativeDatum phiZero rhoStar lam =
      BpTheta2.family phiZero rhoStar lam) ∧
    ∀ cutoff ∈ sourceCutoffs, e ≤ cutoff := by
  let eps1 := Elem.eps1 u
  let eps2 := kappa * Vsharp * |u| ^ (2 * eta) / (16 * Cd)
  let eps3 := kappa * Vflat * |u| ^ eta / (8 * Cc)
  let epsF := 1 / Real.logb 2 (1 / R1fu287.r1fU_UF Λ hΛ c hc₁ hc₂)

  dsimp only
  obtain ⟨heq, he, hn, hz, hc⟩ := hBN_DEF
  subst epsFam
  have hb : ∀ a ∈ ({eps1, eps2, eps3, epsStar, epsMG, epsF} : Finset ℝ),
      epsilon eps1 eps2 eps3 epsStar epsMG epsF ≤ a := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [epsilon] <;> exact min_le_of_right_le (by simp)
  refine ⟨he, min_le_left _ _, hb eps1 (by simp), hb eps2 (by simp), hb eps3 (by simp),
    hb epsStar (by simp), hb epsMG (by simp), hb epsF (by simp), ?_, ?_, ?_, hc⟩
  · intro lam hlam rho hrho
    change (if lam < 0 then _ else _) = _
    rw [ite_eq_left_iff.mpr (fun h => (h hlam.2).elim)]
    exact hn lam hlam rho hrho
  · intro rho hrho
    simpa only [family, lt_self_iff_false, ite_false, BpTheta2.family,
      zero_mul, add_zero] using hz rho hrho
  · intro lam hlam
    funext rho
    exact ite_eq_right (not_lt.mpr hlam)

end CriticalCollapse.CovRootB
