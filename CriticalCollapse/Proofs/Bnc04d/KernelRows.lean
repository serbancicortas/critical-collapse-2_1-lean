module

public import CriticalCollapse.Proofs.Bnc04c.BoundedCarrier

@[expose] public section

namespace CriticalCollapse.Bnc04d

open Set MeasureTheory Filter Bnc04b Bnc04c

/-- Positive weighted row measure for the characteristic kernels of
. Its base measure will be a restricted interval measure. -/
noncomputable def kernelMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (k : α → ℝ) : Measure α :=
  μ.withDensity (fun x => ENNReal.ofReal (k x))

/-- Graph node BNC09-04: an integrable positive
characteristic kernel gives a finite row measure. -/
theorem bnc0904_kernelMeasure_finite {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {k : α → ℝ} (hk : Integrable k μ) (hn : 0 ≤ᵐ[μ] k) :
    IsFiniteMeasure (kernelMeasure μ k) := by
  apply MeasureTheory.isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal hk hn]
  exact ENNReal.ofReal_ne_top

/-- Graph node BNC09-04: the mass of a positive
kernel row is exactly its classical integral. -/
theorem bnc0904_kernelMeasure_mass {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {k : α → ℝ} (hk : Integrable k μ) (hn : 0 ≤ᵐ[μ] k) :
    (kernelMeasure μ k).real univ = ∫ x, k x ∂μ := by
  rw [kernelMeasure,measureReal_def,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  exact (integral_eq_lintegral_of_nonneg_ae hn hk.aestronglyMeasurable).symm

/-- The actual weighted kernel functional on the unrestricted source
bounded-function space,. It extends the ordinary integral
and is positive, using the landed norm-preserving row extension. -/
noncomputable def kernelFunctional {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (k : α → ℝ) (hk : Integrable k μ) (hn : 0 ≤ᵐ[μ] k) :
    BoundedFields α →L[ℝ] ℝ :=
  letI := bnc0904_kernelMeasure_finite hk hn
  rowFunctional (kernelMeasure μ k)

/-- Graph node BNC09-04: the positive kernel's
classical mass bounds its extended functional norm. -/
theorem bnc0904_kernelFunctional_norm {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (k : α → ℝ) (hk : Integrable k μ) (hn : 0 ≤ᵐ[μ] k) :
    ‖kernelFunctional μ k hk hn‖ ≤ ∫ x, k x ∂μ := by
  have := bnc0904_kernelMeasure_finite hk hn
  exact (bnc0904_rowFunctional_norm (kernelMeasure μ k)).trans_eq
    (bnc0904_kernelMeasure_mass hk hn)

/-- Pullback of arbitrary bounded fields by a characteristic slice map,
. No measurability of a field is required. -/
noncomputable def boundedPullback {α β : Type*} (s : β → α) :
    BoundedFields α →L[ℝ] BoundedFields β :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun x => f (s x),memℓp_infty ⟨‖f‖,by
        rintro _ ⟨x,rfl⟩
        exact lp.norm_apply_le_norm ENNReal.top_ne_zero f (s x)⟩⟩
      map_add' := by intro f g; apply lp.ext; rfl
      map_smul' := by intro c f; apply lp.ext; rfl }
    1 (by
      intro f
      simpa only [one_mul] using lp.norm_le_of_forall_le (norm_nonneg f)
        (fun x => lp.norm_apply_le_norm ENNReal.top_ne_zero f (s x)))

/-- Graph node BNC09-04: evaluation of the bounded
slice pullback is the actual pointwise field value. -/
@[simp] theorem bnc0904_boundedPullback_apply {α β : Type*} (s : β → α)
    (f : BoundedFields α) (x : β) : boundedPullback s f x = f (s x) := rfl

/-- Graph node BNC09-04: characteristic restriction
has operator norm at most one on the exact supremum-norm carrier. -/
theorem bnc0904_boundedPullback_norm {α β : Type*} (s : β → α) :
    ‖boundedPullback s‖ ≤ 1 := by
  apply LinearMap.mkContinuous_norm_le
  norm_num

/-- Graph node BNC09-04: the extended positive
kernel functional agrees with ordinary weighted integration whenever the
weighted input is integrable. This includes all actual continuous jets. -/
theorem bnc0904_kernelFunctional_integral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (k : α → ℝ) (hk : Integrable k μ) (hn : 0 ≤ᵐ[μ] k)
    (f : BoundedFields α) (hf : Integrable (fun x => k x*f x) μ) :
    kernelFunctional μ k hk hn f = ∫ x, k x*f x ∂μ := by
  have hmeas := hk.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hfin : ∀ᵐ x ∂μ, ENNReal.ofReal (k x) < (⊤ : ENNReal) := ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  have hi : Integrable (fun x => f x) (kernelMeasure μ k) := by
    apply (integrable_withDensity_iff_integrable_smul₀' hmeas hfin).mpr
    apply hf.congr
    filter_upwards [hn] with x hx
    simp only [ENNReal.toReal_ofReal hx,smul_eq_mul]
  have := bnc0904_kernelMeasure_finite hk hn
  rw [kernelFunctional,bnc0904_rowFunctional_integral _ f hi]
  rw [kernelMeasure,integral_withDensity_eq_integral_toReal_smul₀ hmeas hfin]
  apply integral_congr_ae
  filter_upwards [hn] with x hx
  simp only [ENNReal.toReal_ofReal hx,smul_eq_mul]

/-- Assembly of uniformly bounded characteristic row functionals on the
pointwise bounded carrier of. -/
noncomputable def boundedRowOperator {α β : Type*}
    (L : β → BoundedFields α →L[ℝ] ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hL : ∀ x, ‖L x‖ ≤ K) : BoundedFields α →L[ℝ] BoundedFields β :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun x => L x f,memℓp_infty ⟨K*‖f‖,by
        rintro _ ⟨x,rfl⟩
        exact ((L x).le_opNorm f).trans (mul_le_mul_of_nonneg_right (hL x) (norm_nonneg f))⟩⟩
      map_add' := by intro f g; apply lp.ext; funext x; exact map_add (L x) f g
      map_smul' := by intro c f; apply lp.ext; funext x; exact map_smul (L x) c f }
    K (by
      intro f
      apply lp.norm_le_of_forall_le (mul_nonneg hK (norm_nonneg f))
      intro x
      exact ((L x).le_opNorm f).trans (mul_le_mul_of_nonneg_right (hL x) (norm_nonneg f)))

/-- Graph node BNC09-04: a common characteristic
row-functional bound is the operator bound on the unrestricted sup space. -/
theorem bnc0904_boundedRowOperator_norm {α β : Type*}
    (L : β → BoundedFields α →L[ℝ] ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hL : ∀ x, ‖L x‖ ≤ K) : ‖boundedRowOperator L K hK hL‖ ≤ K :=
  LinearMap.mkContinuous_norm_le _ hK _

/-- Graph node BNC09-04: pointwise evaluation
of an assembled family of characteristic rows. -/
@[simp] theorem bnc0904_boundedRowOperator_apply {α β : Type*}
    (L : β → BoundedFields α →L[ℝ] ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hL : ∀ x, ‖L x‖ ≤ K) (f : BoundedFields α) (x : β) :
    boundedRowOperator L K hK hL f x = L x f := rfl

end CriticalCollapse.Bnc04d
