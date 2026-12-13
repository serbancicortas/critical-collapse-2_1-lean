module

public import CriticalCollapse.Proofs.RiiOwnerB.ChartSourceBounds

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set DoubleNull

/-- Graph node P:main-proposition-region-ii#dV2-r-and-du2-r
(arXiv v1 L.1791): both incoming derivatives transfer through the actual
source chart, including points on its one-sided edges. -/
theorem chart_incoming_second {n : ℕ} {D P : Set (ℝ × ℝ)} {R : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hP : UniqueDiffOn ℝ P)
    (hneg : ∀ p ∈ P, p.2 < 0) (hmap : MapsTo (Eiib299.chartW n) P D)
    (hR : ContDiffOn ℝ 2 R D) {p : ℝ × ℝ} (hp : p ∈ P) :
    partialU P (partialU P (fun q => R (Eiib299.chartW n q))) p =
      partialU D (partialU D R) (Eiib299.chartW n p) := by
  have heq : EqOn (partialU P (fun q => R (Eiib299.chartW n q)))
      (fun q => partialU D R (Eiib299.chartW n q)) P :=
    fun q hq => (chart_partials hP hneg hmap (hR.differentiableOn (by norm_num)) hq).1
  rw [partialU_congr heq hp]
  exact (chart_partials hP hneg hmap
    ((contDiffOn_partialU (n := 1) hR hD).differentiableOn (by norm_num)) hp).1

/-- Graph node P:main-proposition-region-ii#dV2-r-and-du2-r
(arXiv v1 L.1791): restriction to the actual Region I carrier preserves the
frozen incoming second derivative, using its inherited unique derivatives. -/
theorem incoming_second_subset {D S : Set (ℝ × ℝ)} {R : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hS : UniqueDiffOn ℝ S) (hSD : S ⊆ D)
    (hR : ContDiffOn ℝ 2 R D) {p : ℝ × ℝ} (hp : p ∈ S) :
    partialU S (partialU S R) p = partialU D (partialU D R) p := by
  have heq : EqOn (partialU S R) (partialU D R) S := fun q hq =>
    Model2.partialU_subset hSD hS hq (hR.differentiableOn (by norm_num) q (hSD hq))
  rw [partialU_congr heq hp]
  exact Model2.partialU_subset hSD hS hp
    ((contDiffOn_partialU (n := 1) hR hD).differentiableOn (by norm_num) p (hSD hp))

end CriticalCollapse.RiiOwnerB
