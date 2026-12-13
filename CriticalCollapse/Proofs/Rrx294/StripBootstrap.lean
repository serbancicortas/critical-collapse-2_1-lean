module

public import CriticalCollapse.Proofs.Rrx294.StripPointwise
public import CriticalCollapse.Proofs.Rrx294.ApproximateFields
public import CriticalCollapse.Model.IsDoubleNullSolution

@[expose] public section
namespace CriticalCollapse.Rrx294
open Set MeasureTheory Elem NCData

/-- Source and arXiv v1 L.2731-2737:
the scalar error against the explicitly prescribed second-strip approximation. -/
noncomputable def stripPsi (uEnd VEnd : ℝ) (φ : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ := φ p - stripPhiA uEnd VEnd φ p

/-- Graph node RR-65-2:
closed-strip existence and all four corrected dispersion bounds, conditional
on the full open STRIP2-B conclusion. Constants precede the cone and epsilon;
the source A2 background exponent and both loss factors are retained. -/
theorem rr652_of_inputs {n : ℕ} {Λ c eta : ℝ} {VEnd : ℝ → ℝ}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ} {gEnd rVEnd : ℝ → ℝ → ℝ}
    (STRIP2_B : ∃ U0 > 0, U0 ≤ 1 ∧ ∃ epsB > 0, ∃ C > 0,
      ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsB → eps < eps1 uIn →
        IsDoubleNullSolution 3 Λ (strip2 uIn (uEps eps) (VEnd eps)) (Ω eps) (r eps) (φ eps) ∧
        (∀ p ∈ strip2 uIn (uEps eps) (VEnd eps), 0 < r eps p ∧
          0 < partialV (strip2 uIn (uEps eps) (VEnd eps)) (r eps) p ∧
          0 < Ω eps p / partialV (strip2 uIn (uEps eps) (VEnd eps)) (r eps) p) ∧
        ∀ p ∈ (strip2 uIn (uEps eps) (VEnd eps)),
          (∫ t in VEnd eps..p.2, ((partialV (strip2 uIn (uEps eps) (VEnd eps)) (stripPsi (uEps eps) (VEnd eps) (φ eps))) (p.1, t)) ^ 2) +
            (∫ s in p.1..uEps eps, ∫ t in VEnd eps..p.2,
              |s|⁻¹ * ((partialV (strip2 uIn (uEps eps) (VEnd eps)) (stripPsi (uEps eps) (VEnd eps) (φ eps))) (s, t)) ^ 2) ≤
            C * |p.1| ^ (2 + (4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2) - 2 * eta) ∧
          (∫ s in p.1..uEps eps, |s| ^ (c ^ 2) * ((partialU (strip2 uIn (uEps eps) (VEnd eps)) (stripPsi (uEps eps) (VEnd eps) (φ eps))) (s, p.2)) ^ 2) ≤
            C * |p.1| ^ ((5 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) - 2 * eta) ∧
          abs (|p.1| ^ ((cEps c eps) ^ 2) /
              (Ω eps p / partialV (strip2 uIn (uEps eps) (VEnd eps)) (r eps) p) -
              stripInvGammaWeight Λ ((cEps c eps) ^ 2) (uEps eps) (gEnd eps) p) ≤
            C * |p.1| ^ (2 - c ^ 2 * (c ^ 2 + 1) - eta) * (|p.2| ^ ((2 * (n : ℝ) - 1) * (1 - eps) ^ 2) + |p.1| ^ ((cEps c eps) ^ 2 + 2)) ∧
          |partialV (strip2 uIn (uEps eps) (VEnd eps)) (r eps) p -
              stripDvRA Λ ((cEps c eps) ^ 2) (uEps eps) (gEnd eps) (rVEnd eps) p| ≤
            C * |p.1| ^ (2 - c ^ 2 * (c ^ 2 + 1) - eta) * (|p.2| ^ ((2 * (n : ℝ) - 1) * (1 - eps) ^ 2) + |p.1| ^ ((cEps c eps) ^ 2 + 2))) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∃ epsB > 0, ∃ C > 0,
      ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsB → eps < eps1 uIn →
        IsDoubleNullSolution 3 Λ (strip2 uIn (uEps eps) (VEnd eps)) (Ω eps) (r eps) (φ eps) ∧
        (∀ p ∈ strip2 uIn (uEps eps) (VEnd eps), 0 < r eps p ∧
          0 < partialV (strip2 uIn (uEps eps) (VEnd eps)) (r eps) p ∧
          0 < Ω eps p / partialV (strip2 uIn (uEps eps) (VEnd eps)) (r eps) p) ∧
        ∀ p ∈ (strip2 uIn (uEps eps) (VEnd eps)),
          (∫ t in VEnd eps..p.2, ((partialV (strip2 uIn (uEps eps) (VEnd eps)) (stripPsi (uEps eps) (VEnd eps) (φ eps))) (p.1, t)) ^ 2) +
            (∫ s in p.1..uEps eps, ∫ t in VEnd eps..p.2,
              |s|⁻¹ * ((partialV (strip2 uIn (uEps eps) (VEnd eps)) (stripPsi (uEps eps) (VEnd eps) (φ eps))) (s, t)) ^ 2) ≤
            C * |p.1| ^ (2 + (4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2) - 2 * eta) ∧
          (∫ s in p.1..uEps eps, |s| ^ (c ^ 2) * ((partialU (strip2 uIn (uEps eps) (VEnd eps)) (stripPsi (uEps eps) (VEnd eps) (φ eps))) (s, p.2)) ^ 2) ≤
            C * |p.1| ^ ((5 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) - 2 * eta) ∧
          abs (|p.1| ^ ((cEps c eps) ^ 2) /
              (Ω eps p / partialV (strip2 uIn (uEps eps) (VEnd eps)) (r eps) p) -
              stripInvGammaWeight Λ ((cEps c eps) ^ 2) (uEps eps) (gEnd eps) p) ≤
            C * |p.1| ^ (2 - c ^ 2 * (c ^ 2 + 1) - eta) * (|p.2| ^ ((2 * (n : ℝ) - 1) * (1 - eps) ^ 2) + |p.1| ^ ((cEps c eps) ^ 2 + 2)) ∧
          |partialV (strip2 uIn (uEps eps) (VEnd eps)) (r eps) p -
              stripDvRA Λ ((cEps c eps) ^ 2) (uEps eps) (gEnd eps) (rVEnd eps) p| ≤
            C * |p.1| ^ (2 - c ^ 2 * (c ^ 2 + 1) - eta) * (|p.2| ^ ((2 * (n : ℝ) - 1) * (1 - eps) ^ 2) + |p.1| ^ ((cEps c eps) ^ 2 + 2)) := by
  exact STRIP2_B

/-- Graph node P:region-ii-epsilon-part-2-proposition#bootstrap-dispersion:
closed-strip existence and all four corrected dispersion bounds, conditional
on the full open STRIP2-B conclusion. Constants precede the cone and epsilon;
the source A2 background exponent and both loss factors are retained. -/
theorem regionIIEpsilonPart2_bootstrapDispersion_of_inputs {n : ℕ} {Λ c eta : ℝ} {VEnd : ℝ → ℝ}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ} {gEnd rVEnd : ℝ → ℝ → ℝ}
    (STRIP2_B : ∃ U0 > 0, U0 ≤ 1 ∧ ∃ epsB > 0, ∃ C > 0,
      ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsB → eps < eps1 uIn →
        IsDoubleNullSolution 3 Λ (strip2 uIn (uEps eps) (VEnd eps)) (Ω eps) (r eps) (φ eps) ∧
        (∀ p ∈ strip2 uIn (uEps eps) (VEnd eps), 0 < r eps p ∧
          0 < partialV (strip2 uIn (uEps eps) (VEnd eps)) (r eps) p ∧
          0 < Ω eps p / partialV (strip2 uIn (uEps eps) (VEnd eps)) (r eps) p) ∧
        ∀ p ∈ (strip2 uIn (uEps eps) (VEnd eps)),
          (∫ t in VEnd eps..p.2, ((partialV (strip2 uIn (uEps eps) (VEnd eps)) (stripPsi (uEps eps) (VEnd eps) (φ eps))) (p.1, t)) ^ 2) +
            (∫ s in p.1..uEps eps, ∫ t in VEnd eps..p.2,
              |s|⁻¹ * ((partialV (strip2 uIn (uEps eps) (VEnd eps)) (stripPsi (uEps eps) (VEnd eps) (φ eps))) (s, t)) ^ 2) ≤
            C * |p.1| ^ (2 + (4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2) - 2 * eta) ∧
          (∫ s in p.1..uEps eps, |s| ^ (c ^ 2) * ((partialU (strip2 uIn (uEps eps) (VEnd eps)) (stripPsi (uEps eps) (VEnd eps) (φ eps))) (s, p.2)) ^ 2) ≤
            C * |p.1| ^ ((5 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) - 2 * eta) ∧
          abs (|p.1| ^ ((cEps c eps) ^ 2) /
              (Ω eps p / partialV (strip2 uIn (uEps eps) (VEnd eps)) (r eps) p) -
              stripInvGammaWeight Λ ((cEps c eps) ^ 2) (uEps eps) (gEnd eps) p) ≤
            C * |p.1| ^ (2 - c ^ 2 * (c ^ 2 + 1) - eta) * (|p.2| ^ ((2 * (n : ℝ) - 1) * (1 - eps) ^ 2) + |p.1| ^ ((cEps c eps) ^ 2 + 2)) ∧
          |partialV (strip2 uIn (uEps eps) (VEnd eps)) (r eps) p -
              stripDvRA Λ ((cEps c eps) ^ 2) (uEps eps) (gEnd eps) (rVEnd eps) p| ≤
            C * |p.1| ^ (2 - c ^ 2 * (c ^ 2 + 1) - eta) * (|p.2| ^ ((2 * (n : ℝ) - 1) * (1 - eps) ^ 2) + |p.1| ^ ((cEps c eps) ^ 2 + 2))) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∃ epsB > 0, ∃ C > 0,
      ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsB → eps < eps1 uIn →
        IsDoubleNullSolution 3 Λ (strip2 uIn (uEps eps) (VEnd eps)) (Ω eps) (r eps) (φ eps) ∧
        (∀ p ∈ strip2 uIn (uEps eps) (VEnd eps), 0 < r eps p ∧
          0 < partialV (strip2 uIn (uEps eps) (VEnd eps)) (r eps) p ∧
          0 < Ω eps p / partialV (strip2 uIn (uEps eps) (VEnd eps)) (r eps) p) ∧
        ∀ p ∈ (strip2 uIn (uEps eps) (VEnd eps)),
          (∫ t in VEnd eps..p.2, ((partialV (strip2 uIn (uEps eps) (VEnd eps)) (stripPsi (uEps eps) (VEnd eps) (φ eps))) (p.1, t)) ^ 2) +
            (∫ s in p.1..uEps eps, ∫ t in VEnd eps..p.2,
              |s|⁻¹ * ((partialV (strip2 uIn (uEps eps) (VEnd eps)) (stripPsi (uEps eps) (VEnd eps) (φ eps))) (s, t)) ^ 2) ≤
            C * |p.1| ^ (2 + (4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2) - 2 * eta) ∧
          (∫ s in p.1..uEps eps, |s| ^ (c ^ 2) * ((partialU (strip2 uIn (uEps eps) (VEnd eps)) (stripPsi (uEps eps) (VEnd eps) (φ eps))) (s, p.2)) ^ 2) ≤
            C * |p.1| ^ ((5 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) - 2 * eta) ∧
          abs (|p.1| ^ ((cEps c eps) ^ 2) /
              (Ω eps p / partialV (strip2 uIn (uEps eps) (VEnd eps)) (r eps) p) -
              stripInvGammaWeight Λ ((cEps c eps) ^ 2) (uEps eps) (gEnd eps) p) ≤
            C * |p.1| ^ (2 - c ^ 2 * (c ^ 2 + 1) - eta) * (|p.2| ^ ((2 * (n : ℝ) - 1) * (1 - eps) ^ 2) + |p.1| ^ ((cEps c eps) ^ 2 + 2)) ∧
          |partialV (strip2 uIn (uEps eps) (VEnd eps)) (r eps) p -
              stripDvRA Λ ((cEps c eps) ^ 2) (uEps eps) (gEnd eps) (rVEnd eps) p| ≤
            C * |p.1| ^ (2 - c ^ 2 * (c ^ 2 + 1) - eta) * (|p.2| ^ ((2 * (n : ℝ) - 1) * (1 - eps) ^ 2) + |p.1| ^ ((cEps c eps) ^ 2 + 2)) := by
  exact STRIP2_B

end CriticalCollapse.Rrx294
