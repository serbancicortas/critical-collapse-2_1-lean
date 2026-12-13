module

public import CriticalCollapse.Proofs.RiiOwnerC.ExtensionFrozen

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set
open scoped ContDiff

/-- Source regularity adapter for RII-SM (RII-MAIN-GAPS 6.5): its full
three-field C-infinity conclusion upgrades the standing C2 solution to
every finite solution class, with the same equations and domain. -/
theorem solution_all_orders {D : Set (ℝ × ℝ)} {Λ : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hRiiSm : ContDiffOn ℝ ∞ Ω2 D ∧ ContDiffOn ℝ ∞ r D ∧ ContDiffOn ℝ ∞ φ D) :
    ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ D Ω2 r φ := by
  obtain ⟨_, hU, _, _, _, hpos, heqs⟩ := hSol
  intro k hk
  exact ⟨hk, hU, (contDiffOn_infty.1 hRiiSm.1) k,
    (contDiffOn_infty.1 hRiiSm.2.1) (k + 1), (contDiffOn_infty.1 hRiiSm.2.2) k,
    hpos, heqs⟩

/-- Transport adapter for the Region II regularity assembly (BRANCH-ZERO,
R0.1 and S2): a continuous extension of a within-domain V derivative gives
a continuous extension of its primitive on the frozen Region II domain. -/
theorem primitive_extension {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    {f : ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (regionIIV n c Λ uIn))
    (hV : ∃ F : ℝ × ℝ → ℝ,
      ContinuousOn F (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn F (partialV (regionIIV n c Λ uIn) f) (regionIIV n c Λ uIn)) :
    ∃ F : ℝ × ℝ → ℝ,
      ContinuousOn F (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn F f (regionIIV n c Λ uIn) := by
  have hR := b0Region_eq_regionIIV hn hc Λ uIn
  obtain ⟨F, hFc, hFe⟩ := hV
  have h := B0.reg41_extend_of_partialV (uIn := uIn) (g := f) (H := F)
    (by omega : 1 ≤ n) hΛ
    (by simpa only [hR] using hf)
    (by simpa only [hR, b0Cone_eq_coneC0Minus] using hFc)
    (by simpa only [hR] using hFe)
  simpa only [hR, b0Cone_eq_coneC0Minus] using h

/-- Regularity adapter for the Region II third-derivative nodes (paper
L.1789, L.1813): their highest pure-V extensions already imply all six
Q1' clauses, by two integrations, without quantitative lower-jet premises. -/
theorem pureV_extensions_of_third {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    {f : ℝ × ℝ → ℝ}
    (hU : UniqueDiffOn ℝ (regionIIV n c Λ uIn))
    (hf : ContDiffOn ℝ 3 f (regionIIV n c Λ uIn))
    (h3 : ∃ F : ℝ × ℝ → ℝ,
      ContinuousOn F (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn F (partialV (regionIIV n c Λ uIn)
        (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) f)))
        (regionIIV n c Λ uIn)) :
    ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      ∃ F : ℝ × ℝ → ℝ,
        ContinuousOn F (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
        EqOn F (B0.reg41PureVWord (regionIIV n c Λ uIn) j f)
          (regionIIV n c Λ uIn) := by
  have h1 : ContDiffOn ℝ 2 (partialV (regionIIV n c Λ uIn) f)
      (regionIIV n c Λ uIn) := Calc.contDiffOn_partialV hU hf
  have h2 : ContDiffOn ℝ 1
      (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) f))
      (regionIIV n c Λ uIn) := Calc.contDiffOn_partialV hU h1
  have e2 := primitive_extension hn hc hΛ (h2.differentiableOn (by norm_num)) h3
  have e1 := primitive_extension hn hc hΛ (h1.differentiableOn (by norm_num)) e2
  intro j hj hj3
  interval_cases j <;> simpa only [B0.reg41PureVWord] using (by assumption)

/-- Q0/Q1' assembly for Region II from just the two highest pure-V
extensions (arXiv v1 L.1848, L.1813). The lower extensions are derived by FTC. -/
theorem reg41Inputs_of_topJets {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hSmooth : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (regionIIV n c Λ uIn) Ω2 r φ)
    (hRadius : ∀ u1 : ℝ, u1 < 0 →
      ∀ V1 ∈ Ioo (coordV n (vCurve c Λ u1)) 0,
      ∃ b > 0, ∀ p ∈ Icc uIn u1 ×ˢ Ico V1 0, b ≤ r p)
    (hTop : ∀ f ∈ ({φ, fun p => Real.log (Ω2 p)} : Set (ℝ × ℝ → ℝ)),
      ∃ F : ℝ × ℝ → ℝ,
        ContinuousOn F (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
        EqOn F (partialV (regionIIV n c Λ uIn)
          (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) f)))
          (regionIIV n c Λ uIn)) :
    B0.Reg41Inputs n Λ uIn Ω2 r φ := by
  have h3 := hSmooth 3 (by omega)
  have hp := pureV_extensions_of_third hn hc hΛ h3.2.1 h3.2.2.2.2.1
    (hTop φ (by simp))
  have hl := pureV_extensions_of_third hn hc hΛ h3.2.1
    (h3.2.2.1.log (fun p hp => (h3.2.2.2.2.2.1 p hp).ne'))
    (hTop (fun p => Real.log (Ω2 p)) (by simp))
  exact reg41Inputs_of_frozen_clauses hn hc hSmooth hRadius
    (fun j hj hj3 => ⟨hp j hj hj3, hl j hj hj3⟩)

end CriticalCollapse.RiiOwnerC
