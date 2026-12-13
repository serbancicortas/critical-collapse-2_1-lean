module

public import CriticalCollapse.Proofs.Elem.BN01
public import CriticalCollapse.Model.PartialU
public import CriticalCollapse.Model.PartialV

@[expose] public section
namespace CriticalCollapse.Rrx294
open Set Elem

/-- Source main-2026-12-04.tex L.2697-L.2719:
the closed second strip in the renormalized outgoing coordinate. -/
def strip2 (uIn uEnd wEnd : ℝ) : Set (ℝ × ℝ) :=
  {p | uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ wEnd ≤ p.2 ∧ p.2 ≤ 0}

/-- Graph node RR-65-4:
the complete G0-G4, both lapse rows, and joint closed-strip regularity,
conditional on the identical open STRIP2-G predecessor conclusion.
The threshold and coefficient precede the cone and epsilon. -/
theorem rr654_of_inputs {n : ℕ} {c : ℝ} {wEnd : ℝ → ℝ}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (STRIP2_G : ∃ U0 > 0, U0 ≤ 1 ∧ ∃ epsB > 0, ∃ C > 0,
      ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsB → eps < eps1 uIn →
        ContDiffOn ℝ 3 (φ eps) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ContDiffOn ℝ 3 (fun q => Real.log (Ω eps q)) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ContDiffOn ℝ 4 (r eps) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)),
          C⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p ∧
          partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p ≤ C * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
          C⁻¹ * (|p.1| ^ (c ^ 2) / (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ≤ (Ω eps p / (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p)) ∧
          (Ω eps p / (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p)) ≤ C * (|p.1| ^ (c ^ 2) / (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
          C⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω eps p ∧
          Ω eps p ≤ C * |p.1| ^ (c ^ 2) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (φ eps) p| ≤ C * (|p.1| ^ (c ^ 2 + 1) + |p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 : ℝ) / 2)) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) ((fun q => Real.log (Ω eps q))) p| ≤ C * (|p.1| ^ (c ^ 2 + 1) + |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / (c ^ 2 + 2))) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps)) p| ≤ C * (|p.1| ^ (2 * c ^ 2 + 3) + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / (c ^ 2 + 2)) + |p.2| ^ (2 * (n : ℝ) - 2)) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) p| ≤ C * (|p.1| ^ (2 * c ^ 2 + 2) + |p.2| ^ ((n : ℝ) - 2) * |p.1| ^ (-(1 : ℝ) / 2)) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) ((fun q => Real.log (Ω eps q)))) p| ≤ C * (|p.1| ^ (2 * c ^ 2 + 2) + |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2))) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps))) p| ≤ C * (|p.1| ^ (3 * c ^ 2 + 4) + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2)) + |p.2| ^ (2 * (n : ℝ) - 3)) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (φ eps))) p| ≤ C * (|p.1| ^ (3 * c ^ 2 + 3) + |p.2| ^ ((n : ℝ) - 3) * |p.1| ^ (-(1 : ℝ) / 2) + |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2)) * |p.1| ^ (c ^ 2 + 1))) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∃ epsB > 0, ∃ C > 0,
      ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsB → eps < eps1 uIn →
        ContDiffOn ℝ 3 (φ eps) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ContDiffOn ℝ 3 (fun q => Real.log (Ω eps q)) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ContDiffOn ℝ 4 (r eps) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)),
          C⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p ∧
          partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p ≤ C * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
          C⁻¹ * (|p.1| ^ (c ^ 2) / (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ≤ (Ω eps p / (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p)) ∧
          (Ω eps p / (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p)) ≤ C * (|p.1| ^ (c ^ 2) / (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
          C⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω eps p ∧
          Ω eps p ≤ C * |p.1| ^ (c ^ 2) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (φ eps) p| ≤ C * (|p.1| ^ (c ^ 2 + 1) + |p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 : ℝ) / 2)) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) ((fun q => Real.log (Ω eps q))) p| ≤ C * (|p.1| ^ (c ^ 2 + 1) + |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / (c ^ 2 + 2))) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps)) p| ≤ C * (|p.1| ^ (2 * c ^ 2 + 3) + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / (c ^ 2 + 2)) + |p.2| ^ (2 * (n : ℝ) - 2)) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) p| ≤ C * (|p.1| ^ (2 * c ^ 2 + 2) + |p.2| ^ ((n : ℝ) - 2) * |p.1| ^ (-(1 : ℝ) / 2)) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) ((fun q => Real.log (Ω eps q)))) p| ≤ C * (|p.1| ^ (2 * c ^ 2 + 2) + |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2))) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps))) p| ≤ C * (|p.1| ^ (3 * c ^ 2 + 4) + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2)) + |p.2| ^ (2 * (n : ℝ) - 3)) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (φ eps))) p| ≤ C * (|p.1| ^ (3 * c ^ 2 + 3) + |p.2| ^ ((n : ℝ) - 3) * |p.1| ^ (-(1 : ℝ) / 2) + |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2)) * |p.1| ^ (c ^ 2 + 1)) := by
  exact STRIP2_G

/-- Graph node P:region-ii-epsilon-part-2-proposition#c1-pointwise
(main-2026-12-04.tex L.2699-L.2702): all G0-G2 comparisons and derivative rows,
projected from the full open STRIP2-G conclusion with its uniform witnesses. -/
theorem regionIIEpsilonPart2_c1Pointwise_of_inputs {n : ℕ} {c : ℝ} {wEnd : ℝ → ℝ}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (STRIP2_G : ∃ U0 > 0, U0 ≤ 1 ∧ ∃ epsB > 0, ∃ C > 0,
      ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsB → eps < eps1 uIn →
        ContDiffOn ℝ 3 (φ eps) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ContDiffOn ℝ 3 (fun q => Real.log (Ω eps q)) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ContDiffOn ℝ 4 (r eps) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)),
          C⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p ∧
          partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p ≤ C * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
          C⁻¹ * (|p.1| ^ (c ^ 2) / (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ≤ (Ω eps p / (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p)) ∧
          (Ω eps p / (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p)) ≤ C * (|p.1| ^ (c ^ 2) / (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
          C⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω eps p ∧
          Ω eps p ≤ C * |p.1| ^ (c ^ 2) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (φ eps) p| ≤ C * (|p.1| ^ (c ^ 2 + 1) + |p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 : ℝ) / 2)) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) ((fun q => Real.log (Ω eps q))) p| ≤ C * (|p.1| ^ (c ^ 2 + 1) + |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / (c ^ 2 + 2))) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps)) p| ≤ C * (|p.1| ^ (2 * c ^ 2 + 3) + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / (c ^ 2 + 2)) + |p.2| ^ (2 * (n : ℝ) - 2)) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) p| ≤ C * (|p.1| ^ (2 * c ^ 2 + 2) + |p.2| ^ ((n : ℝ) - 2) * |p.1| ^ (-(1 : ℝ) / 2)) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) ((fun q => Real.log (Ω eps q)))) p| ≤ C * (|p.1| ^ (2 * c ^ 2 + 2) + |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2))) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps))) p| ≤ C * (|p.1| ^ (3 * c ^ 2 + 4) + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2)) + |p.2| ^ (2 * (n : ℝ) - 3)) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (φ eps))) p| ≤ C * (|p.1| ^ (3 * c ^ 2 + 3) + |p.2| ^ ((n : ℝ) - 3) * |p.1| ^ (-(1 : ℝ) / 2) + |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2)) * |p.1| ^ (c ^ 2 + 1))) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∃ epsB > 0, ∃ C > 0,
      ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsB → eps < eps1 uIn →
        ∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)),
          C⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p ∧
          partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p ≤ C * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
          C⁻¹ * (|p.1| ^ (c ^ 2) / (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ≤ (Ω eps p / (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p)) ∧
          (Ω eps p / (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p)) ≤ C * (|p.1| ^ (c ^ 2) / (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
          C⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω eps p ∧
          Ω eps p ≤ C * |p.1| ^ (c ^ 2) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (φ eps) p| ≤ C * (|p.1| ^ (c ^ 2 + 1) + |p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 : ℝ) / 2)) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) ((fun q => Real.log (Ω eps q))) p| ≤ C * (|p.1| ^ (c ^ 2 + 1) + |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / (c ^ 2 + 2))) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps)) p| ≤ C * (|p.1| ^ (2 * c ^ 2 + 3) + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / (c ^ 2 + 2)) + |p.2| ^ (2 * (n : ℝ) - 2)) := by
  obtain ⟨U0, hU0, hU1, epsB, heB, C, hC, hG⟩ := STRIP2_G
  refine ⟨U0, hU0, hU1, epsB, heB, C, hC, ?_⟩
  intro uIn hu0 hu1 eps he0 he1 he2 p hp
  rcases (hG uIn hu0 hu1 eps he0 he1 he2).2.2.2 p hp with
    ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, _⟩
  exact ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩

end CriticalCollapse.Rrx294
