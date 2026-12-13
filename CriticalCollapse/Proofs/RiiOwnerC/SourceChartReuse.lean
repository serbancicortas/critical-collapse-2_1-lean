module

public import CriticalCollapse.Proofs.RiiOwnerB.SourceChartSolution
public import CriticalCollapse.Proofs.RiiOwnerC.TopJets

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set
open scoped ContDiff

/-- Source-chart reuse for the Region II higher-jet chain, arXiv v1 L.1301:
the landed covariance theorem transfers every field equation and all finite
regularity orders on the entire source domain, including Region I and C. -/
theorem source_chart_solution {n : ℕ} (hn : 1 ≤ n) {Λ : ℝ}
    {D : Set (ℝ × ℝ)} (hneg : ∀ p ∈ D, p.2 < 0)
    (k : ℕ) {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) :
    IsDoubleNullSolution k Λ ((fun p : ℝ × ℝ => (p.1,coordV n p.2)) '' D)
      (fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω2 (Eiib299.chartW n p))
      (fun p => r (Eiib299.chartW n p)) (fun p => φ (Eiib299.chartW n p)) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hinv (V : ℝ) : RiiX2.inverseVChart (n:ℝ) V = -|V|^(2*n) := by
    unfold RiiX2.inverseVChart
    rw [show 2*(n:ℝ)=((2*n:ℕ):ℝ) by push_cast; rfl,Real.rpow_natCast]
  have H := (NonColl.l94Audit_realChartCovariance hnR k hneg Ω2 r φ).1.mpr hsol
  change IsDoubleNullSolution k Λ ((fun p : ℝ × ℝ => (p.1,coordV n p.2)) '' D) _ _ _ at H
  apply GarfProv.solution_congr (h:=H)
  · rintro p ⟨q,hq,rfl⟩
    have hV : coordV n q.2 < 0 := SmallB151.coordV_neg (hneg q hq)
    dsimp only
    rw [(NonColl.l94Audit_inverseJacobian hnR hV).1,hinv]
    exact mul_comm _ _
  · intro p _
    dsimp only
    rw [hinv]
    rfl
  · intro p _
    dsimp only
    rw [hinv]
    rfl

/-- Chart transfer of the complete RII-SM conclusion on the entire source
carrier. C-infinity regularity follows from the finite-order covariance
exports, at one common source solution and without order-dependent cutoffs. -/
theorem source_chart_smooth {n : ℕ} (hn : 1 ≤ n) {Λ : ℝ}
    {D : Set (ℝ × ℝ)} (hneg : ∀ p ∈ D, p.2 < 0)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hsm : ContDiffOn ℝ ∞ Ω2 D ∧ ContDiffOn ℝ ∞ r D ∧ ContDiffOn ℝ ∞ φ D) :
    let DV := (fun p : ℝ × ℝ => (p.1,coordV n p.2)) '' D
    let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω2 (Eiib299.chartW n p)
    let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
    let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
    IsDoubleNullSolution 2 Λ DV O R Φ ∧
      (ContDiffOn ℝ ∞ O DV ∧ ContDiffOn ℝ ∞ R DV ∧ ContDiffOn ℝ ∞ Φ DV) := by
  intro DV O R Φ
  have H (k : ℕ) : IsDoubleNullSolution (max 2 k) Λ DV O R Φ :=
    source_chart_solution hn hneg (max 2 k)
      (solution_all_orders hsol hsm (max 2 k) (le_max_left _ _))
  refine ⟨source_chart_solution hn hneg 2 hsol,?_,?_,?_⟩
  · apply contDiffOn_infty.mpr
    intro k
    exact (H k).2.2.1.of_le (by exact_mod_cast le_max_right 2 k)
  · apply contDiffOn_infty.mpr
    intro k
    exact (H k).2.2.2.1.of_le (by exact_mod_cast Nat.le_add_right_of_le (le_max_right 2 k))
  · apply contDiffOn_infty.mpr
    intro k
    exact (H k).2.2.2.2.1.of_le (by exact_mod_cast le_max_right 2 k)

end CriticalCollapse.RiiOwnerC
