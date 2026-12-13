module

public import CriticalCollapse.Proofs.RiiOwnerB.RegionGeometry
public import CriticalCollapse.Proofs.NonColl.RealCovariance
public import CriticalCollapse.Proofs.GarfProv.Bridge

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set

/-- Graph nodes RII-C0B, RII-DUPHI and the Region II pointwise transport
steps (arXiv v1 L.1301, L.1684): the actual source solution in the (u,V) chart,
with the exact factor 2n|V|^(2n-1) in the lapse. The landed covariance theorem
supplies all five equations and the full finite-order regularity. -/
theorem regionII_source_chart_solution {n : ℕ} (hn : 1 ≤ n) {c Λ uIn : ℝ}
    (k : ℕ) {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ (regionII c Λ uIn) Ω2 r φ) :
    IsDoubleNullSolution k Λ (regionIIV n c Λ uIn)
      (fun p => (2 * (n : ℝ) * |p.2| ^ (2 * (n : ℝ) - 1)) * Ω2 (Eiib299.chartW n p))
      (fun p => r (Eiib299.chartW n p)) (fun p => φ (Eiib299.chartW n p)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hinv (V : ℝ) : RiiX2.inverseVChart (n : ℝ) V = -|V| ^ (2 * n) := by
    unfold RiiX2.inverseVChart
    rw [show 2 * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
  have H := (NonColl.l94Audit_realChartCovariance hnR k
    (fun p (hp : p ∈ regionII c Λ uIn) => hp.2.2.2) Ω2 r φ).1.mpr hsol
  change IsDoubleNullSolution k Λ (regionIIV n c Λ uIn) _ _ _ at H
  apply GarfProv.solution_congr (h := H)
  · intro p hp
    have hV := ((SmallB151.regionIIV_iff hn c Λ uIn p).1 hp).2.2.2
    dsimp only
    rw [(NonColl.l94Audit_inverseJacobian hnR hV).1, hinv]
    exact mul_comm _ _
  · intro p _
    dsimp only
    rw [hinv]
    rfl
  · intro p _
    dsimp only
    rw [hinv]
    rfl

end CriticalCollapse.RiiOwnerB
