module

public import CriticalCollapse.Proofs.Riasm275.Curvature

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set

/-- Paper L751: components of the circular metric in the coordinate order
(u,v,theta). The lapse argument is Omega squared. Polar coordinates are
nondegenerate only where the radius is nonzero. -/
noncomputable def metric (Ω r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Fin 3 → Fin 3 → ℝ :=
  !![0, -Ω p / 2, 0; -Ω p / 2, 0, 0; 0, 0, r p ^ 2]

/-- Paper L751: inverse components of the circular
metric, valid where both Omega squared and r are nonzero. -/
noncomputable def inverseMetric (Ω r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Fin 3 → Fin 3 → ℝ :=
  !![0, -2 / Ω p, 0; -2 / Ω p, 0, 0; 0, 0, (r p ^ 2)⁻¹]

/-- Paper L751-L769: coordinate differentiation of a theta-independent
field, using the frozen within-domain derivatives in the two null directions. -/
noncomputable def coordinatePartial (D : Set (ℝ × ℝ)) (i : Fin 3)
    (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  if i = 0 then partialU D f else if i = 1 then partialV D f else fun _ => 0

/-- Paper L756: the Levi-Civita Christoffel formula for the circular metric.
The upper index is first; the remaining two indices are lower indices. -/
noncomputable def christoffel (D : Set (ℝ × ℝ)) (Ω r : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) (a i j : Fin 3) : ℝ :=
  (1/2 : ℝ) * ∑ b : Fin 3, inverseMetric Ω r p a b *
    (coordinatePartial D i (fun q => metric Ω r q b j) p +
     coordinatePartial D j (fun q => metric Ω r q b i) p -
     coordinatePartial D b (fun q => metric Ω r q i j) p)

/-- Paper L758-L762: Ricci is the contraction of the curvature of the
coordinate Levi-Civita connection, with the sign used in the paper. -/
noncomputable def ricci (D : Set (ℝ × ℝ)) (Ω r : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) (i j : Fin 3) : ℝ :=
  ∑ a : Fin 3,
    (coordinatePartial D a (fun q => christoffel D Ω r q a i j) p -
     coordinatePartial D j (fun q => christoffel D Ω r q a i a) p +
     ∑ b : Fin 3, (christoffel D Ω r p a a b * christoffel D Ω r p b i j -
       christoffel D Ω r p a j b * christoffel D Ω r p b i a))

/-- Paper L131,L751-L762: actual coordinate scalar curvature is the metric
trace of the Ricci tensor, rather than the Einstein on-shell expression.
Its geometric interpretation in this polar chart requires r nonzero. -/
noncomputable def scalarCurvature (D : Set (ℝ × ℝ)) (Ω r : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, inverseMetric Ω r p i j * ricci D Ω r p i j

/-- Graph node RIA-SG, metric bridge (arXiv v1 L.810): the displayed inverse
really is the inverse metric away from the polar axis. -/
theorem metric_inverse {Ω r : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hΩ : Ω p ≠ 0) (hr : r p ≠ 0) (i j : Fin 3) :
    ∑ a : Fin 3, metric Ω r p i a * inverseMetric Ω r p a j =
      if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [metric, inverseMetric, Fin.sum_univ_succ, hr] <;> field_simp

/-- Graph node RIA-SG, metric bridge (arXiv v1 L.810): the polar metric
loses invertibility on the centre; this chart cannot define curvature there. -/
theorem metric_centre_degenerate {Ω r : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hr : r p = 0) : ∀ i : Fin 3, metric Ω r p i 2 = 0 := by
  intro i
  fin_cases i <;> simp [metric, hr]

end CriticalCollapse.Riasm275.MetricBridge
