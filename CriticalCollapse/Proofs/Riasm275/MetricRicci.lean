module

public import CriticalCollapse.Proofs.Riasm275.MetricDifferential

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set

/-- Graph node RIA-SG, metric bridge (arXiv v1 L.817-821): substitution of
all computed Christoffel symbols in the Ricci contraction is valid on D. -/
theorem ricci_eq_explicit {D : Set (ℝ × ℝ)} {Ω r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hΩ : DifferentiableOn ℝ Ω D)
    (hr : DifferentiableOn ℝ r D) {p : ℝ × ℝ} (hp : p ∈ D)
    (i j : Fin 3) :
    ricci D Ω r p i j = ∑ a : Fin 3,
      (coordinatePartial D a (fun q => explicitChristoffel D Ω r q a i j) p -
       coordinatePartial D j (fun q => explicitChristoffel D Ω r q a i a) p +
       ∑ b : Fin 3, (explicitChristoffel D Ω r p a a b *
          explicitChristoffel D Ω r p b i j -
        explicitChristoffel D Ω r p a j b * explicitChristoffel D Ω r p b i a)) := by
  have he (a i j : Fin 3) : EqOn (fun q => christoffel D Ω r q a i j)
      (fun q => explicitChristoffel D Ω r q a i j) D :=
    fun q hq => christoffel_explicit (hD q hq) (hΩ q hq) (hr q hq) a i j
  unfold ricci
  apply Finset.sum_congr rfl
  intro a _
  rw [coordinatePartial_congr (he a i j) hp,
    coordinatePartial_congr (he a i a) hp]
  simp_rw [christoffel_explicit (hD p hp) (hΩ p hp) (hr p hp)]

/-- Graph node RIA-SG, metric bridge (arXiv v1 L.818): the uv Ricci component
computed from the connection, before applying the quotient rule. -/
theorem ricci_uv_raw {D : Set (ℝ × ℝ)} {Ω r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hΩ : DifferentiableOn ℝ Ω D)
    (hr : DifferentiableOn ℝ r D) {p : ℝ × ℝ} (hp : p ∈ D) :
    ricci D Ω r p 0 1 =
      -partialV D (fun q => (Ω q)⁻¹ * partialU D Ω q) p -
       partialV D (fun q => (r q)⁻¹ * partialU D r q) p -
       (r p)⁻¹ * partialU D r p * ((r p)⁻¹ * partialV D r p) := by
  rw [ricci_eq_explicit hD hΩ hr hp]
  simp [explicitChristoffel, Fin.sum_univ_succ, coordinatePartial, partialU, partialV]
  ring

/-- Graph node RIA-SG, metric bridge (arXiv v1 L.818): the vu Ricci component
computed directly without presupposing Ricci symmetry. -/
theorem ricci_vu_raw {D : Set (ℝ × ℝ)} {Ω r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hΩ : DifferentiableOn ℝ Ω D)
    (hr : DifferentiableOn ℝ r D) {p : ℝ × ℝ} (hp : p ∈ D) :
    ricci D Ω r p 1 0 =
      -partialU D (fun q => (Ω q)⁻¹ * partialV D Ω q) p -
       partialU D (fun q => (r q)⁻¹ * partialV D r q) p -
       (r p)⁻¹ * partialU D r p * ((r p)⁻¹ * partialV D r p) := by
  rw [ricci_eq_explicit hD hΩ hr hp]
  simp [explicitChristoffel, Fin.sum_univ_succ, coordinatePartial, partialU, partialV]
  ring

/-- Graph node RIA-SG, metric bridge (arXiv v1 L.817): the theta-theta Ricci
component computed directly from all connection terms. -/
theorem ricci_theta_raw {D : Set (ℝ × ℝ)} {Ω r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hΩ : DifferentiableOn ℝ Ω D)
    (hr : DifferentiableOn ℝ r D) {p : ℝ × ℝ} (hp : p ∈ D) :
    ricci D Ω r p 2 2 =
      partialU D (fun q => 2 * (Ω q)⁻¹ * r q * partialV D r q) p +
      partialV D (fun q => 2 * (Ω q)⁻¹ * r q * partialU D r q) p +
      ((Ω p)⁻¹ * partialU D Ω p - (r p)⁻¹ * partialU D r p) *
        (2 * (Ω p)⁻¹ * r p * partialV D r p) +
      ((Ω p)⁻¹ * partialV D Ω p - (r p)⁻¹ * partialV D r p) *
        (2 * (Ω p)⁻¹ * r p * partialU D r p) := by
  rw [ricci_eq_explicit hD hΩ hr hp]
  simp [explicitChristoffel, Fin.sum_univ_succ, coordinatePartial, partialU, partialV]
  ring

/-- Graph node RIA-SG, metric bridge (arXiv v1 L.137,L751): only uv, vu and
theta-theta components contribute to the scalar contraction. -/
theorem scalar_contraction (D : Set (ℝ × ℝ)) (Ω r : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) :
    scalarCurvature D Ω r p = -2 / Ω p *
      (ricci D Ω r p 0 1 + ricci D Ω r p 1 0) +
      (r p ^ 2)⁻¹ * ricci D Ω r p 2 2 := by
  simp [scalarCurvature, inverseMetric, Fin.sum_univ_succ]
  ring

end CriticalCollapse.Riasm275.MetricBridge
