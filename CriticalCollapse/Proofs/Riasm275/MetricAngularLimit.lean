module

public import CriticalCollapse.Proofs.Riasm275.MetricAngularSecond

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): the first
angular coefficient stays uniformly bounded for coordinate vectors. -/
theorem angularCoefficient_basis_bound (p : Fin 3 → ℝ) (i j k : Fin 3) :
    |angularCoefficient p (Pi.single i 1) (Pi.single j 1) (Pi.single k 1)| ≤ 4 := by
  have hb (l : Fin 3) : |(Pi.single l 1 : Fin 3 → ℝ) 1|+|(Pi.single l 1 : Fin 3 → ℝ) 2| ≤ 1 := by
    fin_cases l <;> simp
  have H := angularCoefficient_bound p (Pi.single i 1) (Pi.single j 1) (Pi.single k 1)
  calc
    _ ≤ _ := H
    _ ≤ 4*1*1*1 := by gcongr <;> exact hb _
    _ = _ := by norm_num

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L756): the
actual second jet of an angular metric remainder tends to zero whenever
its value, first jet and second jet have the required divided radial
limits. Every angular factor is controlled without assigning an axis limit. -/
theorem angularProduct_second_tendsto_zero {E : Set (Fin 3 → ℝ)} {H : (Fin 3 → ℝ) → ℝ} {t : ℝ}
    (hE : UniqueDiffOn ℝ E) (hH : DifferentiableOn ℝ H E)
    (hOff : ∀ p ∈ E, cartesianRadius p ≠ 0 → ContDiffWithinAt ℝ 2 H E p)
    (h0 : Tendsto (fun p => H p/cartesianRadius p^2)
      (𝓝[{p | p ∈ E ∧ cartesianRadius p ≠ 0}] ![t,0,0]) (𝓝 0))
    (h1 : ∀ l : Fin 3, Tendsto (fun p => fderivWithin ℝ H E p (Pi.single l 1)/cartesianRadius p)
      (𝓝[{p | p ∈ E ∧ cartesianRadius p ≠ 0}] ![t,0,0]) (𝓝 0))
    (h2 : ∀ k l : Fin 3, Tendsto (fun p => fderivWithin ℝ
      (fun q => fderivWithin ℝ H E q (Pi.single l 1)) E p (Pi.single k 1))
      (𝓝[{p | p ∈ E ∧ cartesianRadius p ≠ 0}] ![t,0,0]) (𝓝 0)) (k l i j : Fin 3) :
    Tendsto (fun p => fderivWithin ℝ (fun q => fderivWithin ℝ
      (fun z => H z*radialProjection z (Pi.single i 1)*radialProjection z (Pi.single j 1))
      E q (Pi.single l 1)) E p (Pi.single k 1))
      (𝓝[{p | p ∈ E ∧ cartesianRadius p ≠ 0}] ![t,0,0]) (𝓝 0) := by
  have hb (p : Fin 3 → ℝ) : |radialProjection p (Pi.single i 1)*radialProjection p (Pi.single j 1)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (radialProjection_basis_bound p i) (radialProjection_basis_bound p j)
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have H1 := tendsto_zero_mul_bounded (h2 k l) (Filter.Eventually.of_forall hb)
  have H2 := tendsto_zero_mul_bounded (h1 l)
    (Filter.Eventually.of_forall (fun p => angularCoefficient_basis_bound p i j k))
  have Hrad := tendsto_zero_mul_bounded h0
    (Filter.Eventually.of_forall (fun p => radialProjection_basis_bound p k))
  have Hsub := (h1 k).sub Hrad
  simp only [sub_zero] at Hsub
  have H3 := tendsto_zero_mul_bounded Hsub
    (Filter.Eventually.of_forall (fun p => angularCoefficient_basis_bound p i j l))
  have H4 := tendsto_zero_mul_bounded h0
    (Filter.Eventually.of_forall (fun p => angularSecondCoefficient_basis_bound p i j l k))
  have HH := ((H1.add H2).add H3).add H4
  simp only [zero_add] at HH
  apply HH.congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hpartial : DifferentiableWithinAt ℝ
      (fun q => fderivWithin ℝ H E q (Pi.single l 1)) E p :=
    ((hOff p hp.1 hp.2).fderivWithin_right_apply (m := 1) contDiffWithinAt_const hE
      (by norm_num) hp.1).differentiableWithinAt one_ne_zero
  have he := angularProduct_second_off hE hH hp.1 hp.2
    (Pi.single i 1) (Pi.single j 1) (Pi.single l 1) (Pi.single k 1) hpartial
  rw [he]
  ring

end CriticalCollapse.Riasm275.MetricBridge
