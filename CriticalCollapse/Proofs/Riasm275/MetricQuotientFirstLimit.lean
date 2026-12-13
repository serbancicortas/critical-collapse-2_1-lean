module

public import CriticalCollapse.Proofs.Riasm275.MetricQuotientLimit

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): a divided
source remainder norm controls the corresponding signed lifted remainder. -/
theorem orbitLift_divided_value_tendsto {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {t : ℝ} {n : ℕ}
    (h0 : Tendsto (fun q => ‖f q‖/radialCoordinate q^n)
      (𝓝[{q : ℝ × ℝ | q ∈ D ∧ q.1 < q.2}] (t,t)) (𝓝 0)) :
    Tendsto (fun p => f (cartesianOrbitPoint p)/cartesianRadius p^n)
      (𝓝[{p | p ∈ cartesianDomain D ∧ cartesianRadius p ≠ 0}] ![t,0,0]) (𝓝 0) := by
  have H := h0.comp (cartesianOrbitPoint_tendsto_off D t)
  simp only [Function.comp_def,radialCoordinate_cartesianOrbitPoint] at H
  apply squeeze_zero_norm' (a := fun p => ‖f (cartesianOrbitPoint p)‖/cartesianRadius p^n)
  · exact Filter.Eventually.of_forall (fun p => by
      simp only [norm_div,Real.norm_eq_abs,abs_pow,
        abs_of_nonneg (show 0 ≤ cartesianRadius p from Real.sqrt_nonneg _),le_refl])
  · exact H

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810; RI-GAPS-A
L135-L136): the divided cubic remainder gives the normalized radius
remainder divided by radius squared, jointly off the centre. -/
theorem orbitQuotient_value_divided_tendsto {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {t : ℝ}
    (h0 : Tendsto (fun q => ‖f q‖/radialCoordinate q^3)
      (𝓝[{q : ℝ × ℝ | q ∈ D ∧ q.1 < q.2}] (t,t)) (𝓝 0)) :
    Tendsto (fun p => (f (cartesianOrbitPoint p)/cartesianRadius p)/cartesianRadius p^2)
      (𝓝[{p | p ∈ cartesianDomain D ∧ cartesianRadius p ≠ 0}] ![t,0,0]) (𝓝 0) := by
  convert orbitLift_divided_value_tendsto h0 using 1
  funext p
  simp only [div_eq_mul_inv]
  ring

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810; RI-GAPS-A
L135-L136): the first actual normalized-radius remainder partial divided
by radius tends to zero, as required by differentiated angular factors. -/
theorem orbitQuotient_first_divided_tendsto {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {t : ℝ}
    (hE : UniqueDiffOn ℝ (cartesianDomain D)) (hf : DifferentiableOn ℝ f D)
    (haxis : ∀ s, (s,s) ∈ D → fderivWithin ℝ f D (s,s) = 0)
    (h0 : Tendsto (fun q => ‖f q‖/radialCoordinate q^3)
      (𝓝[{q : ℝ × ℝ | q ∈ D ∧ q.1 < q.2}] (t,t)) (𝓝 0))
    (h1 : Tendsto (fun q => ‖fderivWithin ℝ f D q‖/radialCoordinate q^2)
      (𝓝[{q : ℝ × ℝ | q ∈ D ∧ q.1 < q.2}] (t,t)) (𝓝 0)) (l : Fin 3) :
    Tendsto (fun p => fderivWithin ℝ (fun q => f (cartesianOrbitPoint q)/cartesianRadius q)
      (cartesianDomain D) p (Pi.single l 1)/cartesianRadius p)
      (𝓝[{p | p ∈ cartesianDomain D ∧ cartesianRadius p ≠ 0}] ![t,0,0]) (𝓝 0) := by
  have H1 := orbitLift_first_divided_tendsto hE hf h1 l
  have H0 := tendsto_zero_mul_bounded (orbitLift_divided_value_tendsto h0)
    (Filter.Eventually.of_forall (fun p => radialProjection_basis_bound p l))
  have H := H1.sub H0
  simp only [sub_zero] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [radialDivide_first_off (hE _ hp.1) (orbitLift_differentiable hf haxis _ hp.1) hp.2]
  simp only [div_eq_mul_inv]
  ring

end CriticalCollapse.Riasm275.MetricBridge
