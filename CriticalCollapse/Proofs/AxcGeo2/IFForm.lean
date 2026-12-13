module

public import CriticalCollapse.Proofs.AxcGeo2.Carriers
public import CriticalCollapse.Proofs.AxcGeo2.LowerBound
public import CriticalCollapse.Proofs.AxcGeo2.TransportCalculus

@[expose] public section

namespace CriticalCollapse.AxcGeo2

open Set MeasureTheory AxcK3Verified

namespace C1Class

variable {η Λ : ℝ} (X : C1Class η Λ)

/-- Graph node GT-AXC#if-form (CTMAIN-ORDER §B.2 L.242-L.247):
the scalar field P is continuous up to the corner. -/
theorem continuous_p : ContinuousOn (scalarP η X.φ) (quadrant η) :=
  (c1_partialU_continuous X.eta_pos X.phi_regular).neg

/-- Graph node GT-AXC#if-form (CTMAIN-ORDER §B.2 L.242-L.247):
the scalar field Q is continuous up to the corner. -/
theorem continuous_q : ContinuousOn (scalarQ η X.φ) (quadrant η) :=
  c1_partialV_continuous X.eta_pos X.phi_regular

/-- Graph node GT-AXC#if-form (CTMAIN-ORDER §B.2 L.243):
the radius source extends continuously across the corner. -/
theorem continuous_radiusSource : ContinuousOn (radiusSource Λ X.r X.ω) (quadrant η) :=
  (continuousOn_const.mul X.omega_regular.continuousOn.rexp).mul X.r_regular.continuousOn

/-- Graph node GT-AXC#if-form (CTMAIN-ORDER §B.2 L.244):
the metric source extends continuously across the corner. -/
theorem continuous_omegaSource : ContinuousOn (omegaSource η Λ X.ω X.φ) (quadrant η) :=
  (X.continuous_p.mul X.continuous_q).add
    (continuousOn_const.mul X.omega_regular.continuousOn.rexp)

/-- Graph node GT-AXC#if-form (CTMAIN-ORDER §B.2 L.245-L.247):
the scalar mixed source is continuous off the corner. -/
theorem continuous_scalarSource : ContinuousOn (scalarSource η X.r X.φ)
    (quadrant η \ {(0, 0)}) := by
  have hA : ContinuousOn (radiusA η X.r) (quadrant η \ {(0, 0)}) :=
    (c1_partialV_continuous X.eta_pos X.r_regular).mono sdiff_subset
  have hB : ContinuousOn (radiusB η X.r) (quadrant η \ {(0, 0)}) :=
    (c1_partialU_continuous X.eta_pos X.r_regular).mono sdiff_subset
  exact ((hA.mul (X.continuous_p.mono sdiff_subset)).sub
    (hB.mul (X.continuous_q.mono sdiff_subset))).div
    (continuousOn_const.mul (X.r_regular.continuousOn.mono sdiff_subset))
    (fun z hz => mul_ne_zero (by norm_num) (X.radius_pos z hz.1 hz.2).ne')

/-- Graph node GT-AXC#if-form (CTMAIN-ORDER §B.1 L.222 and L.230):
the incoming edge P term is minus the one-sided derivative of phi_1. -/
theorem edge_p {x : ℝ} (hx : x ∈ Icc 0 η) :
    scalarP η X.φ (x, 0) =
      -derivWithin (fun t => X.φ (t, 0)) (Icc 0 η) x := by
  have he := (c1_slice_x X.phi_regular hx ⟨le_rfl, X.eta_pos.le⟩).derivWithin
    (uniqueDiffOn_Icc X.eta_pos x hx)
  exact congrArg Neg.neg he.symm

/-- Graph node GT-AXC#if-form (CTMAIN-ORDER §B.1 L.222 and L.231):
the outgoing edge Q term is the one-sided derivative of phi_2. -/
theorem edge_q {y : ℝ} (hy : y ∈ Icc 0 η) :
    scalarQ η X.φ (0, y) =
      derivWithin (fun t => X.φ (0, t)) (Icc 0 η) y := by
  exact ((c1_slice_y X.phi_regular ⟨le_rfl, X.eta_pos.le⟩ hy).derivWithin
    (uniqueDiffOn_Icc X.eta_pos y hy)).symm

/-- Graph node GT-AXC#if-form (CTMAIN-ORDER §B.2 step 2, L.243):
the C1-class radius satisfies (I-r). -/
theorem radius_integral {x y : ℝ} (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η) :
    X.r (x, y) = X.r (x, 0) + X.r (0, y) +
      ∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..y, radiusSource Λ X.r X.ω (s, t) := by
  have he := integral_mixed_rectangle X.eta_pos X.r_regular X.continuous_radiusSource
    (Or.inl (fun z hz => X.radius_mixed z hz.1)) hx hy
  rw [X.corner] at he
  linarith

/-- Graph node GT-AXC#if-form (CTMAIN-ORDER §B.2 step 3, L.244):
the C1-class metric satisfies (I-omega), in either initial mixed order. -/
theorem omega_integral {x y : ℝ} (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η) :
    X.ω (x, y) = X.ω (x, 0) + X.ω (0, y) - X.ω (0, 0) +
      ∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..y, omegaSource η Λ X.ω X.φ (s, t) := by
  have he := integral_mixed_rectangle X.eta_pos X.omega_regular X.continuous_omegaSource
    X.omega_mixed hx hy
  linarith

/-- Graph node GT-AXC#if-form (CTMAIN-ORDER §B.2 step 1, L.242):
the solution radius has a positive global linear lower bound. -/
theorem lowerBound : ∃ c > 0, ∀ z ∈ quadrant η, c * (z.1 + z.2) ≤ X.r z :=
  gtAxcIfForm_lowerBound X.eta_pos X.r_regular X.corner X.slope_y_pos
    X.slope_x_pos X.radius_pos

/-- Graph node GT-AXC#if-form (CTMAIN-ORDER §B.2 step 4, L.245):
the weighted horizontal scalar derivative is exactly the transport source. -/
theorem derivative_sqrt_q {x y : ℝ} (hx : x ∈ Ioo 0 η) (hy : y ∈ Icc 0 η) :
    HasDerivAt (fun t => Real.sqrt (X.r (t, y)) * scalarQ η X.φ (t, y))
      (radiusA η X.r (x, y) * scalarP η X.φ (x, y) /
        (2 * Real.sqrt (X.r (x, y)))) x := by
  have hr := X.radius_pos (x, y) ⟨⟨hx.1.le, hx.2.le⟩, hy⟩
    (fun he => hx.1.ne' (congrArg Prod.fst he))
  have hd := (c1_slice_x X.r_regular ⟨hx.1.le, hx.2.le⟩ hy).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)
  have hq := mixedEquation_x X.eta_pos X.phi_regular X.continuous_scalarSource X.scalar_mixed hx hy
  apply ((hd.sqrt hr.ne').mul hq).congr_deriv
  dsimp [scalarSource, radiusB, scalarQ]
  have hs := Real.sq_sqrt hr.le
  have hn := (Real.sqrt_pos.mpr hr).ne'
  field_simp [hr.ne', hn]
  rw [hs]
  ring

/-- Graph node GT-AXC#if-form (CTMAIN-ORDER §B.2 step 5, L.247):
the weighted vertical scalar derivative is exactly the transport source. -/
theorem derivative_sqrt_p {x y : ℝ} (hx : x ∈ Icc 0 η) (hy : y ∈ Ioo 0 η) :
    HasDerivAt (fun t => Real.sqrt (X.r (x, t)) * scalarP η X.φ (x, t))
      (radiusB η X.r (x, y) * scalarQ η X.φ (x, y) /
        (2 * Real.sqrt (X.r (x, y)))) y := by
  have hr := X.radius_pos (x, y) ⟨hx, ⟨hy.1.le, hy.2.le⟩⟩
    (fun he => hy.1.ne' (congrArg Prod.snd he))
  have hd := (c1_slice_y X.r_regular hx ⟨hy.1.le, hy.2.le⟩).hasDerivAt
    (Icc_mem_nhds hy.1 hy.2)
  have hp := (mixedEquation_y X.eta_pos X.phi_regular X.continuous_scalarSource X.scalar_mixed hx hy).neg
  apply ((hd.sqrt hr.ne').mul hp).congr_deriv
  dsimp [scalarSource, scalarP, radiusA, scalarQ]
  have hs := Real.sq_sqrt hr.le
  have hn := (Real.sqrt_pos.mpr hr).ne'
  field_simp [hr.ne', hn]
  rw [hs]
  ring

/-- Graph node GT-AXC#if-form (CTMAIN-ORDER §B.2 steps 4-5, L.245-L.247):
the P transport integral converges absolutely and satisfies (T-P) on every
vertical slice, including the initial and outer edges. -/
theorem transport_p_data {x y : ℝ} (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η) :
    IntervalIntegrable (fun t => radiusB η X.r (x, t) * scalarQ η X.φ (x, t) /
      (2 * Real.sqrt (X.r (x, t)))) volume 0 y ∧
    Real.sqrt (X.r (x, y)) * scalarP η X.φ (x, y) =
      Real.sqrt (X.r (x, 0)) * scalarP η X.φ (x, 0) +
      ∫ t in (0 : ℝ)..y, radiusB η X.r (x, t) * scalarQ η X.φ (x, t) /
        (2 * Real.sqrt (X.r (x, t))) := by
  obtain ⟨c, hc, hbound⟩ := X.lowerBound
  have hmap : MapsTo (fun t : ℝ => (x, t)) (Icc 0 y) (quadrant η) :=
    fun t ht => ⟨hx, ⟨ht.1, ht.2.trans hy.2⟩⟩
  have hr := X.r_regular.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn hmap
  have hp := X.continuous_p.comp
    (continuous_const.prodMk continuous_id).continuousOn hmap
  have hn := ((c1_partialU_continuous X.eta_pos X.r_regular).mul X.continuous_q).comp
    (continuous_const.prodMk continuous_id).continuousOn hmap
  have hl : ∀ t ∈ Icc 0 y, c * t ≤ X.r (x, t) := by
    intro t ht
    have hb := hbound (x, t) (hmap ht)
    have hc0 := mul_nonneg hc.le hx.1
    dsimp at hb
    nlinarith
  exact ⟨sqrt_kernel_integrable hy.1 hc hr hn hl,
    sqrt_transport_ftc hy.1 hc hr hp hn hl
      (fun t ht => X.derivative_sqrt_p hx ⟨ht.1, ht.2.trans_le hy.2⟩)⟩

/-- Graph node GT-AXC#if-form (CTMAIN-ORDER §B.2 steps 4-5, L.245-L.247):
the Q transport integral converges absolutely and satisfies (T-Q) on every
horizontal slice, including the initial and outer edges. -/
theorem transport_q_data {x y : ℝ} (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η) :
    IntervalIntegrable (fun t => radiusA η X.r (t, y) * scalarP η X.φ (t, y) /
      (2 * Real.sqrt (X.r (t, y)))) volume 0 x ∧
    Real.sqrt (X.r (x, y)) * scalarQ η X.φ (x, y) =
      Real.sqrt (X.r (0, y)) * scalarQ η X.φ (0, y) +
      ∫ t in (0 : ℝ)..x, radiusA η X.r (t, y) * scalarP η X.φ (t, y) /
        (2 * Real.sqrt (X.r (t, y))) := by
  obtain ⟨c, hc, hbound⟩ := X.lowerBound
  have hmap : MapsTo (fun t : ℝ => (t, y)) (Icc 0 x) (quadrant η) :=
    fun t ht => ⟨⟨ht.1, ht.2.trans hx.2⟩, hy⟩
  have hr := X.r_regular.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn hmap
  have hq := X.continuous_q.comp
    (continuous_id.prodMk continuous_const).continuousOn hmap
  have hn := ((c1_partialV_continuous X.eta_pos X.r_regular).mul X.continuous_p).comp
    (continuous_id.prodMk continuous_const).continuousOn hmap
  have hl : ∀ t ∈ Icc 0 x, c * t ≤ X.r (t, y) := by
    intro t ht
    have hb := hbound (t, y) (hmap ht)
    have hc0 := mul_nonneg hc.le hy.1
    dsimp at hb
    nlinarith
  exact ⟨sqrt_kernel_integrable hx.1 hc hr hn hl,
    sqrt_transport_ftc hx.1 hc hr hq hn hl
      (fun t ht => X.derivative_sqrt_q ⟨ht.1, ht.2.trans_le hx.2⟩ hy)⟩

end C1Class

/-- Graph node GT-AXC#if-form (CTMAIN-ORDER §B.1 L.227-L.232):
a continuous field on the closed quadrant is bounded and continuous off c. -/
theorem isTransportField_of_continuous {η : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (quadrant η)) : IsTransportField η f := by
  refine ⟨hf.mono sdiff_subset, ?_⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hf.abs
  exact ⟨M, fun z hz => hM ⟨z, hz, rfl⟩⟩

/-- Graph node GT-AXC#if-form (CTMAIN-ORDER §B.2, Lemma U0, L.237-L.247):
every C1-class solution is an integral-form solution, with both absolutely
convergent sqrt-radius transports and a positive global linear radius bound.
Either mixed-derivative order is accepted independently for phi and omega. -/
theorem gtAxcIfForm {η Λ : ℝ} (X : C1Class η Λ) :
    IsIFSolution η Λ X.r X.ω X.φ ∧
      ∃ c > 0, ∀ z ∈ quadrant η, c * (z.1 + z.2) ≤ X.r z := by
  refine ⟨?_, X.lowerBound⟩
  exact {
    p_field := isTransportField_of_continuous X.continuous_p
    q_field := isTransportField_of_continuous X.continuous_q
    radius_source_field := isTransportField_of_continuous X.continuous_radiusSource
    omega_source_field := isTransportField_of_continuous X.continuous_omegaSource
    radius_pos := X.radius_pos
    radius_integral := fun _ hx _ hy => X.radius_integral hx hy
    omega_integral := fun _ hx _ hy => X.omega_integral hx hy
    transport_p := fun _ hx _ hy _ => (X.transport_p_data hx hy).2
    transport_q := fun _ hx _ hy _ => (X.transport_q_data hx hy).2
    transport_p_integrable := fun _ hx _ hy => (X.transport_p_data hx hy).1
    transport_q_integrable := fun _ hx _ hy => (X.transport_q_data hx hy).1 }

end CriticalCollapse.AxcGeo2
