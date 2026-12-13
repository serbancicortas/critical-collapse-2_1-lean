module

public import CriticalCollapse.Proofs.Riasm275.MetricOrbitLimit
public import CriticalCollapse.Proofs.Riasm275.MetricRadialDivideJet
public import CriticalCollapse.Proofs.Riasm275.MetricBoundedLimit

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): a divided
source first-differential norm controls the first lifted partial divided
by radius squared. This is a joint off-axis limit. -/
theorem orbitLift_first_divided_tendsto {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {t : ℝ}
    (hE : UniqueDiffOn ℝ (cartesianDomain D)) (hf : DifferentiableOn ℝ f D)
    (h1 : Tendsto (fun q => ‖fderivWithin ℝ f D q‖/radialCoordinate q^2)
      (𝓝[{q : ℝ × ℝ | q ∈ D ∧ q.1 < q.2}] (t,t)) (𝓝 0)) (l : Fin 3) :
    Tendsto (fun p => fderivWithin ℝ (fun q => f (cartesianOrbitPoint q))
      (cartesianDomain D) p (Pi.single l 1)/cartesianRadius p^2)
      (𝓝[{p | p ∈ cartesianDomain D ∧ cartesianRadius p ≠ 0}] ![t,0,0]) (𝓝 0) := by
  have H := h1.comp (cartesianOrbitPoint_tendsto_off D t)
  simp only [Function.comp_def,radialCoordinate_cartesianOrbitPoint] at H
  apply squeeze_zero_norm' (a := fun p => 2*(‖fderivWithin ℝ f D (cartesianOrbitPoint p)‖/cartesianRadius p^2))
  · filter_upwards [self_mem_nhdsWithin] with p hp
    simp only [norm_div,Real.norm_eq_abs,abs_pow,
      abs_of_nonneg (show 0 ≤ cartesianRadius p from Real.sqrt_nonneg _)]
    calc
      _ ≤ (2*‖fderivWithin ℝ f D (cartesianOrbitPoint p)‖)/cartesianRadius p^2 :=
        div_le_div_of_nonneg_right (orbitLift_first_bound (hE _ hp.1) (hf _ hp.1) hp.2 l) (sq_nonneg _)
      _ = _ := by ring
  · simpa using H.const_mul 2

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): divided
source Hessian and first-differential norms control an actual second
lifted partial divided by radius. -/
theorem orbitLift_second_divided_tendsto {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {t : ℝ}
    (hD : UniqueDiffOn ℝ D) (hE : UniqueDiffOn ℝ (cartesianDomain D))
    (hf : ContDiffOn ℝ 2 f D)
    (h1 : Tendsto (fun q => ‖fderivWithin ℝ f D q‖/radialCoordinate q^2)
      (𝓝[{q : ℝ × ℝ | q ∈ D ∧ q.1 < q.2}] (t,t)) (𝓝 0))
    (h2 : Tendsto (fun q => ‖fderivWithin ℝ (fderivWithin ℝ f D) D q‖/radialCoordinate q)
      (𝓝[{q : ℝ × ℝ | q ∈ D ∧ q.1 < q.2}] (t,t)) (𝓝 0)) (k l : Fin 3) :
    Tendsto (fun p => fderivWithin ℝ (fun q => fderivWithin ℝ
      (fun z => f (cartesianOrbitPoint z)) (cartesianDomain D) q (Pi.single l 1))
      (cartesianDomain D) p (Pi.single k 1)/cartesianRadius p)
      (𝓝[{p | p ∈ cartesianDomain D ∧ cartesianRadius p ≠ 0}] ![t,0,0]) (𝓝 0) := by
  have H1 := h1.comp (cartesianOrbitPoint_tendsto_off D t)
  have H2 := h2.comp (cartesianOrbitPoint_tendsto_off D t)
  simp only [Function.comp_def,radialCoordinate_cartesianOrbitPoint] at H1 H2
  apply squeeze_zero_norm' (a := fun p =>
    4*(‖fderivWithin ℝ (fderivWithin ℝ f D) D (cartesianOrbitPoint p)‖/cartesianRadius p)+
      2*(‖fderivWithin ℝ f D (cartesianOrbitPoint p)‖/cartesianRadius p^2))
  · filter_upwards [self_mem_nhdsWithin] with p hp
    simp only [norm_div,Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ cartesianRadius p from Real.sqrt_nonneg _)]
    calc
      _ ≤ (4*‖fderivWithin ℝ (fderivWithin ℝ f D) D (cartesianOrbitPoint p)‖+
          2*‖fderivWithin ℝ f D (cartesianOrbitPoint p)‖/cartesianRadius p)/cartesianRadius p :=
        div_le_div_of_nonneg_right (orbitLift_second_bound hD hE hf hp.1 hp.2 k l) (Real.sqrt_nonneg _)
      _ = _ := by simp only [div_eq_mul_inv]; ring
  · simpa using (H2.const_mul 4).add (H1.const_mul 2)

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810; RI-GAPS-A
L135-L136): the actual off-axis second jet of a divided cubic source
remainder tends to zero. The explicit norm-limit inputs are analytic
helper inputs, subsequently proved for the source radius residual. -/
theorem orbitQuotient_second_tendsto_of_norm_limits {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {t : ℝ}
    (hD : UniqueDiffOn ℝ D) (hE : UniqueDiffOn ℝ (cartesianDomain D))
    (hf : ContDiffOn ℝ 2 f D)
    (haxis : ∀ s, (s,s) ∈ D → fderivWithin ℝ f D (s,s) = 0)
    (h0 : Tendsto (fun q => ‖f q‖/radialCoordinate q^3)
      (𝓝[{q : ℝ × ℝ | q ∈ D ∧ q.1 < q.2}] (t,t)) (𝓝 0))
    (h1 : Tendsto (fun q => ‖fderivWithin ℝ f D q‖/radialCoordinate q^2)
      (𝓝[{q : ℝ × ℝ | q ∈ D ∧ q.1 < q.2}] (t,t)) (𝓝 0))
    (h2 : Tendsto (fun q => ‖fderivWithin ℝ (fderivWithin ℝ f D) D q‖/radialCoordinate q)
      (𝓝[{q : ℝ × ℝ | q ∈ D ∧ q.1 < q.2}] (t,t)) (𝓝 0)) (k l : Fin 3) :
    Tendsto (fun p => fderivWithin ℝ (fun q => fderivWithin ℝ
      (fun z => f (cartesianOrbitPoint z)/cartesianRadius z) (cartesianDomain D) q (Pi.single l 1))
      (cartesianDomain D) p (Pi.single k 1))
      (𝓝[{p | p ∈ cartesianDomain D ∧ cartesianRadius p ≠ 0}] ![t,0,0]) (𝓝 0) := by
  let E := cartesianDomain D
  let F := fun p => f (cartesianOrbitPoint p)
  have hF : DifferentiableOn ℝ F E := orbitLift_differentiable
    (hf.differentiableOn (by norm_num)) haxis
  have H0norm := h0.comp (cartesianOrbitPoint_tendsto_off D t)
  simp only [Function.comp_def,radialCoordinate_cartesianOrbitPoint] at H0norm
  have H0 : Tendsto (fun p => F p/cartesianRadius p^3)
      (𝓝[{p | p ∈ E ∧ cartesianRadius p ≠ 0}] ![t,0,0]) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun p => ‖F p‖/cartesianRadius p^3)
    · exact Filter.Eventually.of_forall (fun p => by
        simp only [norm_div,Real.norm_eq_abs,abs_pow,
          abs_of_nonneg (show 0 ≤ cartesianRadius p from Real.sqrt_nonneg _),le_refl])
    · exact H0norm
  have Hsecond := orbitLift_second_divided_tendsto hD hE hf h1 h2 k l
  have Hl := tendsto_zero_mul_bounded (orbitLift_first_divided_tendsto hE
    (hf.differentiableOn (by norm_num)) h1 l)
    (Filter.Eventually.of_forall (fun p => radialProjection_basis_bound p k))
  have Hk := tendsto_zero_mul_bounded (orbitLift_first_divided_tendsto hE
    (hf.differentiableOn (by norm_num)) h1 k)
    (Filter.Eventually.of_forall (fun p => radialProjection_basis_bound p l))
  have Hlast := tendsto_zero_mul_bounded H0
    (Filter.Eventually.of_forall (fun p => radialDivide_second_angular_bound p k l))
  have HH := ((Hsecond.sub Hl).sub Hk).sub Hlast
  simp only [sub_zero] at HH
  apply HH.congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hC := orbitLift_contDiffWithinAt_off hf hp.1 hp.2
  have hHZ : DifferentiableWithinAt ℝ (fun q => fderivWithin ℝ F E q (Pi.single l 1)) E p :=
    (hC.fderivWithin_right_apply (m := 1) contDiffWithinAt_const hE
      (by norm_num) hp.1).differentiableWithinAt one_ne_zero
  exact (radialDivide_second_off hE hF hp.1 hp.2 (Pi.single k 1) (Pi.single l 1) hHZ).symm

end CriticalCollapse.Riasm275.MetricBridge
