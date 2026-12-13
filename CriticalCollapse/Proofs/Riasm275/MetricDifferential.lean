module

public import CriticalCollapse.Proofs.Riasm275.MetricBridge

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set

/-- Graph node RIA-SG, metric bridge (arXiv v1 L.810): a coordinate derivative
of a constant theta-independent field vanishes. -/
theorem coordinatePartial_const (D : Set (ℝ × ℝ)) (i : Fin 3) (c : ℝ)
    (p : ℝ × ℝ) : coordinatePartial D i (fun _ => c) p = 0 := by
  fin_cases i <;> simp [coordinatePartial, partialU, partialV]

/-- Graph node RIA-SG, metric bridge (arXiv v1 L.815): coordinate product rule
for the frozen within-domain derivatives. -/
theorem coordinatePartial_mul {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hD : UniqueDiffWithinAt ℝ D p)
    (hf : DifferentiableWithinAt ℝ f D p) (hg : DifferentiableWithinAt ℝ g D p)
    (i : Fin 3) :
    coordinatePartial D i (fun q => f q * g q) p =
      f p * coordinatePartial D i g p + g p * coordinatePartial D i f p := by
  fin_cases i <;>
    simp [coordinatePartial, partialU, partialV, fderivWithin_fun_mul hD hf hg]

/-- Graph node RIA-SG, metric bridge (arXiv v1 L.815): constant scaling of a
coordinate derivative within the source domain. -/
theorem coordinatePartial_const_mul {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hD : UniqueDiffWithinAt ℝ D p)
    (hf : DifferentiableWithinAt ℝ f D p) (i : Fin 3) (c : ℝ) :
    coordinatePartial D i (fun q => c * f q) p =
      c * coordinatePartial D i f p := by
  fin_cases i <;>
    simp [coordinatePartial, partialU, partialV, fderivWithin_const_mul hD hf]

/-- Graph node RIA-SG, metric bridge (arXiv v1 L.815): the logarithmic lapse
has the expected within-domain derivative wherever the lapse is nonzero. -/
theorem coordinatePartial_log {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hD : UniqueDiffWithinAt ℝ D p)
    (hf : DifferentiableWithinAt ℝ f D p) (h0 : f p ≠ 0) (i : Fin 3) :
    coordinatePartial D i (fun q => Real.log (f q)) p =
      (f p)⁻¹ * coordinatePartial D i f p := by
  have H := (hf.hasFDerivWithinAt.log h0).fderivWithin hD
  fin_cases i <;> simp [coordinatePartial, partialU, partialV, H]

/-- Graph node RIA-SG, metric bridge (arXiv v1 L.815): inverse differentiation
in the two null directions, with no differentiability outside D. -/
theorem coordinatePartial_inv {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hD : UniqueDiffWithinAt ℝ D p)
    (hf : DifferentiableWithinAt ℝ f D p) (h0 : f p ≠ 0) (i : Fin 3) :
    coordinatePartial D i (fun q => (f q)⁻¹) p =
      -(f p ^ 2)⁻¹ * coordinatePartial D i f p := by
  have H := ((hasDerivAt_inv h0).comp_hasFDerivWithinAt p
    hf.hasFDerivWithinAt).fderivWithin hD
  simp only [Function.comp_def] at H
  fin_cases i <;> simp [coordinatePartial, partialU, partialV, H]

/-- Graph node RIA-SG, metric bridge (arXiv v1 L.815): coordinate derivatives
only use the values of the field on the solution domain. -/
theorem coordinatePartial_congr {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (h : EqOn f g D) {p : ℝ × ℝ} (hp : p ∈ D) (i : Fin 3) :
    coordinatePartial D i f p = coordinatePartial D i g p := by
  fin_cases i
  · exact Calc.partialU_congr h hp
  · exact Calc.partialV_congr h hp
  · rfl

/-- Paper L756: the nonzero Levi-Civita symbols of the circular metric.
This is a source-defined connection; christoffel_explicit below identifies it
with the metric's Christoffel formula rather than assuming that identity. -/
noncomputable def explicitChristoffel (D : Set (ℝ × ℝ)) (Ω r : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) (a : Fin 3) : Fin 3 → Fin 3 → ℝ :=
  if a = 0 then
    !![(Ω p)⁻¹ * partialU D Ω p, 0, 0;
       0, 0, 0;
       0, 0, 2 * (Ω p)⁻¹ * r p * partialV D r p]
  else if a = 1 then
    !![0, 0, 0;
       0, (Ω p)⁻¹ * partialV D Ω p, 0;
       0, 0, 2 * (Ω p)⁻¹ * r p * partialU D r p]
  else
    !![0, 0, (r p)⁻¹ * partialU D r p;
       0, 0, (r p)⁻¹ * partialV D r p;
       (r p)⁻¹ * partialU D r p, (r p)⁻¹ * partialV D r p, 0]

/-- Graph node RIA-SG, metric bridge (arXiv v1 L.815): all Christoffel
symbols computed from the metric agree with the source list. -/
theorem christoffel_explicit {D : Set (ℝ × ℝ)} {Ω r : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hD : UniqueDiffWithinAt ℝ D p)
    (hΩd : DifferentiableWithinAt ℝ Ω D p)
    (hrd : DifferentiableWithinAt ℝ r D p)
    (a i j : Fin 3) :
    christoffel D Ω r p a i j = explicitChristoffel D Ω r p a i j := by
  have hn (i : Fin 3) : coordinatePartial D i (fun q => -Ω q / 2) p =
      (-1/2 : ℝ) * coordinatePartial D i Ω p := by
    have he : (fun q => -Ω q / 2) = (fun q => (-1/2 : ℝ) * Ω q) := by
      funext q
      ring
    rw [he]
    exact coordinatePartial_const_mul hD hΩd i (-1/2 : ℝ)
  have hs (i : Fin 3) : coordinatePartial D i (fun q => r q ^ 2) p =
      r p * coordinatePartial D i r p + r p * coordinatePartial D i r p := by
    simpa only [pow_two] using coordinatePartial_mul hD hrd hrd i
  by_cases hr : r p = 0
  all_goals fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [christoffel, metric, inverseMetric, explicitChristoffel,
      Fin.sum_univ_succ, coordinatePartial_const, hn, hs, hr] <;>
    simp [coordinatePartial] <;> field_simp <;> ring

end CriticalCollapse.Riasm275.MetricBridge
