module

public import CriticalCollapse.Proofs.Rrx294.StripPointwise

@[expose] public section
namespace CriticalCollapse.Rrx294
open Set Elem

/-- Graph node P:region-ii-epsilon-part-2-proposition#higher-order-pointwise
(arXiv v1 L.2773-2778): all four displayed higher
rows together with J-Q/J-U/J-K, including both T losses and strict compact-interval
admissibility. The two full open predecessor conclusions are explicit; their
thresholds are intersected and their pointwise constants enlarged once. -/
theorem regionIIEpsilonPart2_higherOrderPointwise_of_inputs {n : ℕ} {c : ℝ} {wEnd : ℝ → ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ}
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
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (φ eps))) p| ≤ C * (|p.1| ^ (3 * c ^ 2 + 3) + |p.2| ^ ((n : ℝ) - 3) * |p.1| ^ (-(1 : ℝ) / 2) + |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2)) * |p.1| ^ (c ^ 2 + 1)))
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
  obtain ⟨UG, hUG, hUG1, eG, heG, CG, hCG, hG⟩ := STRIP2_G
  obtain ⟨UJ, hUJ, hUJ1, eJ, heJ, CJ, hCJ, C1, hC1, hJ⟩ := STRIP2_J
  refine ⟨min UG UJ, lt_min hUG hUJ, (min_le_left _ _).trans hUG1,
    min eG eJ, lt_min heG heJ, max CG CJ, hCG.trans_le (le_max_left _ _), C1, hC1, ?_⟩
  intro uIn hu0 hu1
  have huG : -UG ≤ uIn := (neg_le_neg (min_le_left _ _)).trans hu0
  have huJ : -UJ ≤ uIn := (neg_le_neg (min_le_right _ _)).trans hu0
  obtain ⟨hJE, hJK⟩ := hJ uIn huJ hu1
  constructor
  · intro eps he0 he1 he2
    obtain ⟨hφ, hΩ, hr, hj⟩ := hJE eps he0 (he1.trans (min_le_right _ _)) he2
    have hg := (hG uIn huG hu1 eps he0 (he1.trans (min_le_left _ _)) he2).2.2.2
    refine ⟨hφ, hΩ, hr, ?_⟩
    intro p hp
    rcases hg p hp with ⟨_, _, _, _, _, _, _, _, _, g1, g2, g3, g4⟩
    obtain ⟨j3, j4⟩ := hj p hp
    refine ⟨g1.trans ?_, g2.trans ?_, g3.trans ?_, g4.trans ?_, j3.trans ?_, j4.trans ?_⟩
    all_goals gcongr
    all_goals first | exact le_max_left CG CJ | exact le_max_right CG CJ
  · intro epsA epsZ heA heAZ heZ heZ1 eps he p hp
    exact hJK epsA epsZ heA heAZ (heZ.trans (min_le_right _ _)) heZ1 eps he p hp

end CriticalCollapse.Rrx294
