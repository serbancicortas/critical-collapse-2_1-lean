module

public import CriticalCollapse.Proofs.Rrx294.JetCompactBound
public import CriticalCollapse.Proofs.Rrx294.HigherPointwise

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Elem Rrx294

/-- Graph node STRIP2-J, J-K deduction (STRIP2J-CLOSE section 2.3):
the full closed-strip qualitative and weighted J-U clauses imply the
compact-interval bound, with coefficient 8C chosen before cone and interval.
Both strict per-cone admissibility and both T losses are retained. This
intermediate result does not assert the J-U transport estimate. -/
theorem strip2J_compactIntervals {n : ℕ} {c U0 epsB C : ℝ}
    {wEnd : ℝ → ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (hn : 4 ≤ n) (hc : (7 / 8 : ℝ) ≤ c ^ 2)
    (hU0 : U0 ≤ 1) (hC : 0 < C)
    (hwidth : ∀ eps : ℝ, 0 < eps → eps ≤ epsB → -1 ≤ wEnd eps)
    (J_U :
      ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ epsB → eps < eps1 uIn →
        ContDiffOn ℝ 3 (φ eps) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ContDiffOn ℝ 3 (fun q => Real.log (Ω eps q)) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ContDiffOn ℝ 4 (r eps) (strip2 uIn (uEps eps) (wEnd eps)) ∧
        ∀ p ∈ (strip2 uIn (uEps eps) (wEnd eps)),
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) ((fun q => Real.log (Ω eps q))))) p| ≤ C * |uEps eps| ^ (-(1 / (4 * (n : ℝ) - 2))) * (|p.1| ^ (3 * c ^ 2 + 3) + |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2)) + |p.2| ^ ((n : ℝ) - 3) * |uEps eps| ^ (-(1 / 2 : ℝ))) ∧
          |partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps)))) p| ≤ C * |uEps eps| ^ (-(1 / (4 * (n : ℝ) - 2))) * (|p.1| ^ (4 * c ^ 2 + 5) + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / (c ^ 2 + 2)) + |p.2| ^ ((n : ℝ) - 3) + (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) * |p.2| ^ ((n : ℝ) - 3) * |uEps eps| ^ (-(1 / 2 : ℝ)))) :
    ∃ C1 > 0, ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ epsA epsZ : ℝ, 0 < epsA → epsA ≤ epsZ → epsZ ≤ epsB → epsZ < eps1 uIn →
        ∀ eps ∈ Icc epsA epsZ, ∀ p ∈ strip2 uIn (uEps eps) (wEnd eps),
          |partialV (strip2 uIn (uEps eps) (wEnd eps))
            (partialV (strip2 uIn (uEps eps) (wEnd eps))
              (partialV (strip2 uIn (uEps eps) (wEnd eps))
                (fun q => Real.log (Ω eps q)))) p| +
          |partialV (strip2 uIn (uEps eps) (wEnd eps))
            (partialV (strip2 uIn (uEps eps) (wEnd eps))
              (partialV (strip2 uIn (uEps eps) (wEnd eps))
                (partialV (strip2 uIn (uEps eps) (wEnd eps)) (r eps)))) p| ≤
            C1 * (2 : ℝ) ^ ((n : ℝ) / ((2 * (n : ℝ) - 1) * epsA)) ∧
          C1 * (2 : ℝ) ^ ((n : ℝ) / ((2 * (n : ℝ) - 1) * epsA)) ≤
            C1 * (2 : ℝ) ^ (4 / (7 * epsA)) := by
  refine ⟨8 * C, by positivity, ?_⟩
  intro uIn hu0 hu1 epsA epsZ heA heAZ heZ heZ1 eps he p hp
  have he0 : 0 < eps := heA.trans_le he.1
  have heB : eps ≤ epsB := he.2.trans heZ
  have he1 : eps < eps1 uIn := he.2.trans_lt heZ1
  obtain ⟨_, _, _, hJ⟩ := J_U uIn hu0 hu1 eps he0 heB he1
  obtain ⟨hJ3, hJ4⟩ := hJ p hp
  have hpU : |p.1| ≤ 1 := by
    rw [abs_of_nonpos (hp.2.1.trans (uEps_neg he0).le)]
    linarith [hp.1]
  have hpW : |p.2| ≤ 1 := by
    rw [abs_of_nonpos hp.2.2.2]
    linarith [hp.2.2.1, hwidth eps he0 heB]
  exact Rrx294.strip2J_compactBound_of_weighted hn hc heA he.1
    (abs_nonneg _) hpU (abs_nonneg _) hpW hC.le hJ3 hJ4

end CriticalCollapse.RrChainD
