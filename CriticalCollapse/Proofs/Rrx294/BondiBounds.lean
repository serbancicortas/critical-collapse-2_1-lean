module

public import CriticalCollapse.Proofs.Rrx294.BondiJets

@[expose] public section
namespace CriticalCollapse.Rrx294
open Set Elem

/-- Graph node RR-65-5 (arXiv v1 L.2782-2787): all four Bondi families, including the
zeroth gammabar/nphi rows, on the actual radial domains. The full open
predecessor conclusion is explicit; all its inherited qualifications remain. -/
theorem rr655_of_inputs {wEnd : ℝ → ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (RIIE2_M : ∃ U0 > 0, U0 ≤ 1 ∧ ∃ epsB > 0, ∃ C > 0,
      ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsB → eps < eps1 uIn →
      ∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)), ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => Ω eps q / partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) j p| ≤ C * (|p.1| ^ (-2 - (j : ℝ)) + |p.2| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) j p| ≤ C * (|p.1| ^ (-(j : ℝ)) + |p.2| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) 0 p| ≤ C ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (φ eps) j p| ≤ C * (|p.1| ^ (-(j : ℝ)) + |p.2| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) j p| ≤ C * (|p.1| ^ (-1 - (j : ℝ)) + |p.2| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 0 p| ≤ C * |p.1| ^ (-(1 : ℝ))) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∃ epsB > 0, ∃ C > 0,
      ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsB → eps < eps1 uIn →
      ∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)), ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => Ω eps q / partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) j p| ≤ C * (|p.1| ^ (-2 - (j : ℝ)) + |p.2| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) j p| ≤ C * (|p.1| ^ (-(j : ℝ)) + |p.2| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) 0 p| ≤ C ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (φ eps) j p| ≤ C * (|p.1| ^ (-(j : ℝ)) + |p.2| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) j p| ≤ C * (|p.1| ^ (-1 - (j : ℝ)) + |p.2| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 0 p| ≤ C * |p.1| ^ (-(1 : ℝ)) := by
  exact RIIE2_M

/-- Graph node P:region-ii-epsilon-part-2-proposition#bondi-c3-estimates (arXiv v1 L.2782-2787): all four Bondi families, including the
zeroth gammabar/nphi rows, on the actual radial domains. The full open
predecessor conclusion is explicit; all its inherited qualifications remain. -/
theorem regionIIEpsilonPart2_bondiC3Estimates_of_inputs {wEnd : ℝ → ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (RR_65_5 : ∃ U0 > 0, U0 ≤ 1 ∧ ∃ epsB > 0, ∃ C > 0,
      ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsB → eps < eps1 uIn →
      ∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)), ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => Ω eps q / partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) j p| ≤ C * (|p.1| ^ (-2 - (j : ℝ)) + |p.2| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) j p| ≤ C * (|p.1| ^ (-(j : ℝ)) + |p.2| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) 0 p| ≤ C ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (φ eps) j p| ≤ C * (|p.1| ^ (-(j : ℝ)) + |p.2| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) j p| ≤ C * (|p.1| ^ (-1 - (j : ℝ)) + |p.2| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 0 p| ≤ C * |p.1| ^ (-(1 : ℝ))) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∃ epsB > 0, ∃ C > 0,
      ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsB → eps < eps1 uIn →
      ∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)), ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => Ω eps q / partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) j p| ≤ C * (|p.1| ^ (-2 - (j : ℝ)) + |p.2| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) j p| ≤ C * (|p.1| ^ (-(j : ℝ)) + |p.2| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (fun q => -2 * partialU (strip2 uIn (uEps eps) (wEnd eps)) (r eps) q) 0 p| ≤ C ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (φ eps) j p| ≤ C * (|p.1| ^ (-(j : ℝ)) + |p.2| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) j p| ≤ C * (|p.1| ^ (-1 - (j : ℝ)) + |p.2| ^ ((1 : ℝ) / 2) * |p.1| ^ (-(20 : ℝ))) ∧
        |sourceRadialJet (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) 0 p| ≤ C * |p.1| ^ (-(1 : ℝ)) := by
  exact RR_65_5

end CriticalCollapse.Rrx294
