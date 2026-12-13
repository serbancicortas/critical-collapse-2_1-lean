module

public import CriticalCollapse.Proofs.Rrx294.StripPointwise

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Elem Rrx294

/-- Graph node P:region-ii-epsilon-part-2-proposition#c1-pointwise
(arXiv v1 L.2758-2761; audit 28-RrChainD): project every first-order row directly from the full
STRIP2-G conclusion. All three regularity clauses, all thirteen G/lapse rows and the S1
clause are retained in the predecessor hypothesis. -/
theorem regionIIEpsilonPart2_c1Pointwise_of_fullPredecessors {n : ℕ} {c : ℝ} {wEnd : ℝ → ℝ}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (STRIP2_G : ∃ U0 > 0, U0 ≤ 1 ∧ ∃ epsB > 0, ∃ C > 0,
      ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsB → eps < eps1 uIn →
        ContDiffOn ℝ 3 (φ eps) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ContDiffOn ℝ 3 (fun q => Real.log (Ω eps q)) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ContDiffOn ℝ 4 (r eps) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)),
          -- G0: lower radius Jacobian; STRIP2-CLOSE sections 4.1--4.5.
          C⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p ∧
          -- G0: upper radius Jacobian; STRIP2-CLOSE sections 4.1--4.5.
          partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p ≤ C * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
          -- G0: lower Bondi lapse; STRIP2-CLOSE sections 4.1--4.5.
          C⁻¹ * (|p.1| ^ (c ^ 2) / (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ≤ (Ω eps p / (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p)) ∧
          -- G0: upper Bondi lapse; STRIP2-CLOSE sections 4.1--4.5.
          (Ω eps p / (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p)) ≤ C * (|p.1| ^ (c ^ 2) / (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
          -- G0: lower squared lapse; STRIP2-CLOSE sections 4.1--4.5.
          C⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω eps p ∧
          -- G0: upper squared lapse; STRIP2-CLOSE sections 4.1--4.5.
          Ω eps p ≤ C * |p.1| ^ (c ^ 2) ∧
          -- G1: first scalar jet; STRIP2-CLOSE sections 4.1--4.5.
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (φ eps) p| ≤ C * (|p.1| ^ (c ^ 2 + 1) + |p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 : ℝ) / 2)) ∧
          -- L.2701: first logarithmic lapse jet; STRIP2-CLOSE sections 4.1--4.5.
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) ((fun q => Real.log (Ω eps q))) p| ≤ C * (|p.1| ^ (c ^ 2 + 1) + |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / (c ^ 2 + 2))) ∧
          -- G2: second radius jet; STRIP2-CLOSE sections 4.1--4.5.
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps)) p| ≤ C * (|p.1| ^ (2 * c ^ 2 + 3) + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / (c ^ 2 + 2)) + |p.2| ^ (2 * (n : ℝ) - 2)) ∧
          -- G3: second scalar jet; STRIP2-CLOSE sections 4.1--4.5.
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) p| ≤ C * (|p.1| ^ (2 * c ^ 2 + 2) + |p.2| ^ ((n : ℝ) - 2) * |p.1| ^ (-(1 : ℝ) / 2)) ∧
          -- L.2715: second logarithmic lapse jet; STRIP2-CLOSE sections 4.1--4.5.
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) ((fun q => Real.log (Ω eps q)))) p| ≤ C * (|p.1| ^ (2 * c ^ 2 + 2) + |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2))) ∧
          -- G4-r: third radius jet; STRIP2-CLOSE sections 4.1--4.5.
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps))) p| ≤ C * (|p.1| ^ (3 * c ^ 2 + 4) + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2)) + |p.2| ^ (2 * (n : ℝ) - 3)) ∧
          -- G4-phi: third scalar jet; STRIP2-CLOSE sections 4.1--4.5.
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (φ eps))) p| ≤ C * (|p.1| ^ (3 * c ^ 2 + 3) + |p.2| ^ ((n : ℝ) - 3) * |p.1| ^ (-(1 : ℝ) / 2) + |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2)) * |p.1| ^ (c ^ 2 + 1)) ∧
          -- S1: ingoing scalar jet; STRIP2-CLOSE sections 4.1--4.5.
          |partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps) p| ≤ C * |p.1| ^ (-1 : ℝ)) :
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
  obtain ⟨U0,hU0,hU01,epsB,heB,C,hC,hG⟩ := STRIP2_G
  refine ⟨U0,hU0,hU01,epsB,heB,C,hC,?_⟩
  intro uIn huIn huIn0 eps he0 heB' he1 p hp
  have H := (hG uIn huIn huIn0 eps he0 heB' he1).2.2.2 p hp
  obtain ⟨g0rLo,g0rHi,g0gammaLo,g0gammaHi,g0omegaLo,g0omegaHi,
    g1,l2701,g2,_g3,_l2715,_g4r,_g4phi,_s1⟩ := H
  exact ⟨g0rLo,g0rHi,g0gammaLo,g0gammaHi,g0omegaLo,g0omegaHi,g1,l2701,g2⟩

/-- Graph node P:region-ii-epsilon-part-2-proposition#higher-order-pointwise
(arXiv v1 L.2773-2778; STRIP2J-CLOSE section 1.4; audit 28-RrChainD):
intersect the full G and J contracts directly. This retains joint regularity,
both T losses, S1, and the strict compact-interval admissibility conditions. -/
theorem regionIIEpsilonPart2_higherOrderPointwise_of_fullPredecessors {n : ℕ} {c : ℝ} {wEnd : ℝ → ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (STRIP2_G : ∃ U0 > 0, U0 ≤ 1 ∧ ∃ epsB > 0, ∃ C > 0,
      ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsB → eps < eps1 uIn →
        ContDiffOn ℝ 3 (φ eps) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ContDiffOn ℝ 3 (fun q => Real.log (Ω eps q)) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ContDiffOn ℝ 4 (r eps) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)),
          -- G0: lower radius Jacobian; STRIP2-CLOSE sections 4.1--4.5.
          C⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p ∧
          -- G0: upper radius Jacobian; STRIP2-CLOSE sections 4.1--4.5.
          partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p ≤ C * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
          -- G0: lower Bondi lapse; STRIP2-CLOSE sections 4.1--4.5.
          C⁻¹ * (|p.1| ^ (c ^ 2) / (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ≤ (Ω eps p / (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p)) ∧
          -- G0: upper Bondi lapse; STRIP2-CLOSE sections 4.1--4.5.
          (Ω eps p / (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps) p)) ≤ C * (|p.1| ^ (c ^ 2) / (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
          -- G0: lower squared lapse; STRIP2-CLOSE sections 4.1--4.5.
          C⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω eps p ∧
          -- G0: upper squared lapse; STRIP2-CLOSE sections 4.1--4.5.
          Ω eps p ≤ C * |p.1| ^ (c ^ 2) ∧
          -- G1: first scalar jet; STRIP2-CLOSE sections 4.1--4.5.
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (φ eps) p| ≤ C * (|p.1| ^ (c ^ 2 + 1) + |p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 : ℝ) / 2)) ∧
          -- L.2701: first logarithmic lapse jet; STRIP2-CLOSE sections 4.1--4.5.
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) ((fun q => Real.log (Ω eps q))) p| ≤ C * (|p.1| ^ (c ^ 2 + 1) + |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / (c ^ 2 + 2))) ∧
          -- G2: second radius jet; STRIP2-CLOSE sections 4.1--4.5.
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps)) p| ≤ C * (|p.1| ^ (2 * c ^ 2 + 3) + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / (c ^ 2 + 2)) + |p.2| ^ (2 * (n : ℝ) - 2)) ∧
          -- G3: second scalar jet; STRIP2-CLOSE sections 4.1--4.5.
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) p| ≤ C * (|p.1| ^ (2 * c ^ 2 + 2) + |p.2| ^ ((n : ℝ) - 2) * |p.1| ^ (-(1 : ℝ) / 2)) ∧
          -- L.2715: second logarithmic lapse jet; STRIP2-CLOSE sections 4.1--4.5.
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) ((fun q => Real.log (Ω eps q)))) p| ≤ C * (|p.1| ^ (2 * c ^ 2 + 2) + |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2))) ∧
          -- G4-r: third radius jet; STRIP2-CLOSE sections 4.1--4.5.
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps))) p| ≤ C * (|p.1| ^ (3 * c ^ 2 + 4) + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2)) + |p.2| ^ (2 * (n : ℝ) - 3)) ∧
          -- G4-phi: third scalar jet; STRIP2-CLOSE sections 4.1--4.5.
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (φ eps))) p| ≤ C * (|p.1| ^ (3 * c ^ 2 + 3) + |p.2| ^ ((n : ℝ) - 3) * |p.1| ^ (-(1 : ℝ) / 2) + |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2)) * |p.1| ^ (c ^ 2 + 1)) ∧
          -- S1: ingoing scalar jet; STRIP2-CLOSE sections 4.1--4.5.
          |partialU (strip2 uIn (uEps eps) (wEnd eps)) (φ eps) p| ≤ C * |p.1| ^ (-1 : ℝ))
    (STRIP2_J : ∃ U0 > 0, U0 ≤ 1 ∧ ∃ epsB > 0, ∃ C > 0, ∃ C1 > 0,
      ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      (∀ eps : ℝ, 0 < eps → eps ≤ epsB → eps < eps1 uIn →
        ContDiffOn ℝ 3 (φ eps) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ContDiffOn ℝ 3 (fun q => Real.log (Ω eps q)) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ContDiffOn ℝ 4 (r eps) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)),
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) ((fun q => Real.log (Ω eps q))))) p| ≤ C * |uEps eps| ^ (-(1 / (4 * (n : ℝ) - 2))) * (|p.1| ^ (3 * c ^ 2 + 3) + |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2)) + |p.2| ^ ((n : ℝ) - 3) * |uEps eps| ^ (-(1 / 2 : ℝ))) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps)))) p| ≤ C * |uEps eps| ^ (-(1 / (4 * (n : ℝ) - 2))) * (|p.1| ^ (4 * c ^ 2 + 5) + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2)) + |p.2| ^ ((n : ℝ) - 3) + (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) * |p.2| ^ ((n : ℝ) - 3) * |uEps eps| ^ (-(1 / 2 : ℝ)))) ∧
      (∀ epsA epsZ : ℝ, 0 < epsA → epsA ≤ epsZ → epsZ ≤ epsB → epsZ < eps1 uIn →
        ∀ eps ∈ Icc epsA epsZ, ∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)),
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) ((fun q => Real.log (Ω eps q))))) p| + |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps)))) p| ≤
            C1 * (2 : ℝ) ^ ((n : ℝ) / ((2 * (n : ℝ) - 1) * epsA)) ∧
          C1 * (2 : ℝ) ^ ((n : ℝ) / ((2 * (n : ℝ) - 1) * epsA)) ≤
            C1 * (2 : ℝ) ^ (4 / (7 * epsA)))) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∃ epsB > 0, ∃ C > 0, ∃ C1 > 0,
      ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      (∀ eps : ℝ, 0 < eps → eps ≤ epsB → eps < eps1 uIn →
        ContDiffOn ℝ 3 (φ eps) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ContDiffOn ℝ 3 (fun q => Real.log (Ω eps q)) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ContDiffOn ℝ 4 (r eps) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)),
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (φ eps)) p| ≤ C * (|p.1| ^ (2 * c ^ 2 + 2) + |p.2| ^ ((n : ℝ) - 2) * |p.1| ^ (-(1 : ℝ) / 2)) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) ((fun q => Real.log (Ω eps q)))) p| ≤ C * (|p.1| ^ (2 * c ^ 2 + 2) + |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2))) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps))) p| ≤ C * (|p.1| ^ (3 * c ^ 2 + 4) + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2)) + |p.2| ^ (2 * (n : ℝ) - 3)) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (φ eps))) p| ≤ C * (|p.1| ^ (3 * c ^ 2 + 3) + |p.2| ^ ((n : ℝ) - 3) * |p.1| ^ (-(1 : ℝ) / 2) + |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2)) * |p.1| ^ (c ^ 2 + 1)) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) ((fun q => Real.log (Ω eps q))))) p| ≤ C * |uEps eps| ^ (-(1 / (4 * (n : ℝ) - 2))) * (|p.1| ^ (3 * c ^ 2 + 3) + |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2)) + |p.2| ^ ((n : ℝ) - 3) * |uEps eps| ^ (-(1 / 2 : ℝ))) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps)))) p| ≤ C * |uEps eps| ^ (-(1 / (4 * (n : ℝ) - 2))) * (|p.1| ^ (4 * c ^ 2 + 5) + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2)) + |p.2| ^ ((n : ℝ) - 3) + (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) * |p.2| ^ ((n : ℝ) - 3) * |uEps eps| ^ (-(1 / 2 : ℝ)))) ∧
      (∀ epsA epsZ : ℝ, 0 < epsA → epsA ≤ epsZ → epsZ ≤ epsB → epsZ < eps1 uIn →
        ∀ eps ∈ Icc epsA epsZ, ∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)),
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) ((fun q => Real.log (Ω eps q))))) p| + |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps)))) p| ≤
            C1 * (2 : ℝ) ^ ((n : ℝ) / ((2 * (n : ℝ) - 1) * epsA)) ∧
          C1 * (2 : ℝ) ^ ((n : ℝ) / ((2 * (n : ℝ) - 1) * epsA)) ≤
            C1 * (2 : ℝ) ^ (4 / (7 * epsA))) := by
  obtain ⟨UG,hUG,hUG1,eG,heG,CG,hCG,hG⟩ := STRIP2_G
  obtain ⟨UJ,hUJ,hUJ1,eJ,heJ,CJ,hCJ,C1,hC1,hJ⟩ := STRIP2_J
  refine ⟨min UG UJ,lt_min hUG hUJ,(min_le_left _ _).trans hUG1,
    min eG eJ,lt_min heG heJ,max CG CJ,hCG.trans_le (le_max_left _ _),C1,hC1,?_⟩
  intro uIn hu0 hu1
  have huG : -UG ≤ uIn := (neg_le_neg (min_le_left _ _)).trans hu0
  have huJ : -UJ ≤ uIn := (neg_le_neg (min_le_right _ _)).trans hu0
  obtain ⟨hJE,hJK⟩ := hJ uIn huJ hu1
  constructor
  · intro eps he0 he1 he2
    obtain ⟨hφ,hΩ,hr,hj⟩ := hJE eps he0 (he1.trans (min_le_right _ _)) he2
    have hg := (hG uIn huG hu1 eps he0 (he1.trans (min_le_left _ _)) he2).2.2.2
    refine ⟨hφ,hΩ,hr,?_⟩
    intro p hp
    obtain ⟨_g0rLo,_g0rHi,_g0gammaLo,_g0gammaHi,_g0omegaLo,_g0omegaHi,
      _g1,_l2701,_g2,g3,l2715,g4r,g4phi,_s1⟩ := hg p hp
    obtain ⟨j3,j4⟩ := hj p hp
    refine ⟨g3.trans ?_,l2715.trans ?_,g4r.trans ?_,g4phi.trans ?_,j3.trans ?_,j4.trans ?_⟩
    all_goals gcongr
    all_goals first | exact le_max_left CG CJ | exact le_max_right CG CJ
  · intro epsA epsZ heA heAZ heZ heZ1 eps he p hp
    exact hJK epsA epsZ heA heAZ (heZ.trans (min_le_right _ _)) heZ1 eps he p hp

end CriticalCollapse.RrChainD
