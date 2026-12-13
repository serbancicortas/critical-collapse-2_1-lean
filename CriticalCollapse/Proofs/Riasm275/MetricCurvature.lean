module

public import CriticalCollapse.Proofs.Riasm275.MetricRicci

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set

/-- Graph node RIA-SG, metric bridge (arXiv v1 L.817-821): quotient rule for
a coordinate derivative, proved with within-domain derivatives. -/
theorem coordinatePartial_inv_mul {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hD : UniqueDiffWithinAt ℝ D p)
    (hf : DifferentiableWithinAt ℝ f D p) (hg : DifferentiableWithinAt ℝ g D p)
    (h0 : f p ≠ 0) (i : Fin 3) :
    coordinatePartial D i (fun q => (f q)⁻¹ * g q) p =
      (f p)⁻¹ * coordinatePartial D i g p -
      (f p ^ 2)⁻¹ * g p * coordinatePartial D i f p := by
  rw [coordinatePartial_mul (f := fun q => (f q)⁻¹) hD (hf.inv h0) hg i,
    coordinatePartial_inv hD hf h0 i]
  ring

/-- Graph node RIA-SG, metric bridge (arXiv v1 L.817): differentiating the
angular Christoffel symbols before cancellation in Ricci. -/
theorem coordinatePartial_angular {D : Set (ℝ × ℝ)} {Ω r a : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hD : UniqueDiffWithinAt ℝ D p)
    (hΩ : DifferentiableWithinAt ℝ Ω D p)
    (hr : DifferentiableWithinAt ℝ r D p)
    (ha : DifferentiableWithinAt ℝ a D p) (h0 : Ω p ≠ 0) (i : Fin 3) :
    coordinatePartial D i (fun q => 2 * (Ω q)⁻¹ * r q * a q) p =
      2 * (Ω p)⁻¹ * r p * coordinatePartial D i a p +
      2 * (Ω p)⁻¹ * a p * coordinatePartial D i r p -
      2 * (Ω p ^ 2)⁻¹ * r p * a p * coordinatePartial D i Ω p := by
  have he : (fun q => 2 * (Ω q)⁻¹ * r q * a q) =
      (fun q => 2 * ((Ω q)⁻¹ * (r q * a q))) := by funext q; ring
  rw [he, coordinatePartial_const_mul (f := fun q => (Ω q)⁻¹ * (r q * a q))
    hD ((hΩ.inv h0).mul (hr.mul ha)) i 2,
    coordinatePartial_inv_mul (g := fun q => r q * a q) hD hΩ (hr.mul ha) h0 i,
    coordinatePartial_mul hD hr ha i]
  ring

/-- Graph node RIA-SG, metric bridge (arXiv v1 L.817-818): the three Ricci
components needed for the scalar trace agree with the source formulas. -/
theorem ricci_components {D : Set (ℝ × ℝ)} {Ω r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hint : D ⊆ closure (interior D))
    (hΩ : ContDiffOn ℝ 2 Ω D) (hr : ContDiffOn ℝ 2 r D)
    (hΩ0 : ∀ q ∈ D, Ω q ≠ 0) {p : ℝ × ℝ} (hp : p ∈ D) (hr0 : r p ≠ 0) :
    ricci D Ω r p 0 1 =
      -partialU D (partialV D (fun q => Real.log (Ω q))) p -
        (r p)⁻¹ * partialU D (partialV D r) p ∧
    ricci D Ω r p 1 0 =
      -partialU D (partialV D (fun q => Real.log (Ω q))) p -
        (r p)⁻¹ * partialU D (partialV D r) p ∧
    ricci D Ω r p 2 2 = 4 * (Ω p)⁻¹ * r p * partialU D (partialV D r) p := by
  have hΩd := hΩ.differentiableOn (by norm_num)
  have hrd := hr.differentiableOn (by norm_num)
  have hud := (Calc.contDiffOn_partialU (n := 1) hD hr).differentiableOn one_ne_zero
  have hvd := (Calc.contDiffOn_partialV (n := 1) hD hr).differentiableOn one_ne_zero
  have hc := Calc.partialV_partialU_comm hD hint hr hp
  have hlog := hΩ.log hΩ0
  have hlogc := Calc.partialV_partialU_comm hD hint hlog hp
  have hlu : EqOn (fun q => (Ω q)⁻¹ * partialU D Ω q)
      (partialU D (fun q => Real.log (Ω q))) D := by
    intro q hq
    exact (coordinatePartial_log (hD q hq) (hΩd q hq) (hΩ0 q hq) 0).symm
  have hlv : EqOn (fun q => (Ω q)⁻¹ * partialV D Ω q)
      (partialV D (fun q => Real.log (Ω q))) D := by
    intro q hq
    exact (coordinatePartial_log (hD q hq) (hΩd q hq) (hΩ0 q hq) 1).symm
  have hru := coordinatePartial_inv_mul (hD p hp) (hrd p hp) (hud p hp) hr0 1
  have hrv := coordinatePartial_inv_mul (hD p hp) (hrd p hp) (hvd p hp) hr0 0
  have hau := coordinatePartial_angular (hD p hp) (hΩd p hp) (hrd p hp)
    (hvd p hp) (hΩ0 p hp) 0
  have hav := coordinatePartial_angular (hD p hp) (hΩd p hp) (hrd p hp)
    (hud p hp) (hΩ0 p hp) 1
  simp [coordinatePartial] at hru hrv hau hav
  constructor
  · rw [ricci_uv_raw hD hΩd hrd hp, Calc.partialV_congr hlu hp, hlogc, hru, hc]
    field_simp
    ring
  constructor
  · rw [ricci_vu_raw hD hΩd hrd hp, Calc.partialU_congr hlv hp, hrv]
    field_simp
    ring
  · rw [ricci_theta_raw hD hΩd hrd hp, hau, hav, hc]
    field_simp [hΩ0 p hp, hr0]
    ring

/-- Graph node RIA-SG, metric bridge (arXiv v1 L.810-828): scalar curvature
computed solely from the metric and its derivatives, before Einstein's equations. -/
theorem scalar_formula {D : Set (ℝ × ℝ)} {Ω r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hint : D ⊆ closure (interior D))
    (hΩ : ContDiffOn ℝ 2 Ω D) (hr : ContDiffOn ℝ 2 r D)
    (hΩ0 : ∀ q ∈ D, Ω q ≠ 0) {p : ℝ × ℝ} (hp : p ∈ D) (hr0 : r p ≠ 0) :
    scalarCurvature D Ω r p =
      4 * (Ω p)⁻¹ * partialU D (partialV D (fun q => Real.log (Ω q))) p +
      8 * (Ω p)⁻¹ * (r p)⁻¹ * partialU D (partialV D r) p := by
  obtain ⟨huv,hvu,htt⟩ := ricci_components hD hint hΩ hr hΩ0 hp hr0
  rw [scalar_contraction, huv, hvu, htt]
  field_simp [hΩ0 p hp, hr0]
  ring

/-- Graph node RIA-SG, metric bridge (arXiv v1 L.822-828; RI-GAPS-A L329):
the actual coordinate scalar curvature equals the traced Einstein expression
at every solution point where the polar chart is nondegenerate. -/
theorem scalar_eq_doubleNull {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution k Λ D Ω r φ)
    (hint : D ⊆ closure (interior D)) {p : ℝ × ℝ} (hp : p ∈ D) (hr : r p ≠ 0) :
    scalarCurvature D Ω r p = doubleNullScalarCurvature Λ D Ω φ p := by
  have hΩ : ContDiffOn ℝ 2 Ω D := hs.2.2.1.of_le (by exact_mod_cast hs.1)
  have hrr : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le
    (by exact_mod_cast (show 2 ≤ k + 1 by have := hs.1; omega))
  rw [scalar_formula hs.2.1 hint hΩ hrr (fun q hq => (hs.2.2.2.2.2.1 q hq).ne') hp hr]
  obtain ⟨_,hrwave,howave,_,_⟩ := hs.2.2.2.2.2.2 p hp
  have hΩ0 := (hs.2.2.2.2.2.1 p hp).ne'
  unfold doubleNullScalarCurvature
  have heR : partialU D (partialV D r) p = Λ * Ω p * r p / 2 := by linarith
  have heO : partialU D (partialV D (fun q => Real.log (Ω q))) p =
      -partialU D φ p * partialV D φ p + Λ * Ω p / 2 := by linarith
  rw [heR, heO]
  field_simp
  ring

end CriticalCollapse.Riasm275.MetricBridge
