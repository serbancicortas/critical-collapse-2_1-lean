module

public import Mathlib
public import CriticalCollapse.Proofs.Bnc04b.Commutation
public import CriticalCollapse.Proofs.Bnc04b.BlockResolvent

@[expose] public section

namespace CriticalCollapse.Bnc04c

open Set MeasureTheory

/-- All bounded real functions, with their actual supremum norm, as required
by. No measurability or continuity condition is imposed. -/
abbrev BoundedFields (α : Type*) := lp (fun _ : α => ℝ) ⊤

/-- The source bounded-function Banach carrier on the exact punctured
quadrant of. Values are pointwise, not ae classes. -/
abbrev QuadrantFields (uEdge η : ℝ) :=
  BoundedFields (Bnc04b.bncPuncturedQuadrant uEdge η)

/-- Graph node BNC09-04: the unrestricted source carrier
is complete in the supremum norm. -/
theorem bnc0904_boundedFields_complete (α : Type*) : CompleteSpace (BoundedFields α) :=
  inferInstance

/-- Graph node BNC09-04: membership in the source
carrier is exactly boundedness of the values, without hidden regularity. -/
theorem bnc0904_boundedFields_iff {α : Type*} (f : α → ℝ) :
    Memℓp f ⊤ ↔ ∃ C : ℝ, ∀ x, |f x| ≤ C := by
  rw [memℓp_infty_iff]
  constructor
  · rintro ⟨C,hC⟩
    exact ⟨C,fun x => by simpa using hC ⟨x,rfl⟩⟩
  · rintro ⟨C,hC⟩
    refine ⟨C,?_⟩
    rintro _ ⟨x,rfl⟩
    simpa using hC x

/-- Graph node BNC09-04: boundedness of each
pointwise row transfers directly to the operator norm on the source carrier. -/
theorem bnc0904_boundedFields_opNorm {α β : Type*}
    (A : BoundedFields α →L[ℝ] BoundedFields β) {K : ℝ} (hK : 0 ≤ K)
    (hrow : ∀ f x, |A f x| ≤ K*‖f‖) : ‖A‖ ≤ K := by
  apply A.opNorm_le_bound hK
  intro f
  exact lp.norm_le_of_forall_le (mul_nonneg hK (norm_nonneg f))
    (fun x => by simpa using hrow f x)

/-- The subspace on which the classical integral for a finite positive row
measure is defined.; this is an auxiliary subspace of the
unrestricted bounded carrier, not a replacement for it. -/
noncomputable def rowIntegrableSubspace {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    Submodule ℝ (BoundedFields α) where
  carrier := {f | Integrable (fun x => f x) μ}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    exact hf.add hg
  smul_mem' := by
    intro c f hf
    exact hf.smul c

/-- The classical row integral as a linear map on its natural subspace,
. -/
noncomputable def rowIntegralLinear {α : Type*} [MeasurableSpace α]
    (μ : Measure α) : rowIntegrableSubspace μ →ₗ[ℝ] ℝ where
  toFun := fun f => ∫ x, f.val x ∂μ
  map_add' := by
    intro f g
    change (∫ x, f.val x + g.val x ∂μ) = _
    exact integral_add f.property g.property
  map_smul' := by
    intro c f
    change (∫ x, c * f.val x ∂μ) = c * (∫ x, f.val x ∂μ)
    exact integral_const_mul c _

/-- The classical integral on the integrable bounded subspace, corresponding
to one transport row in. Its norm is at most the row mass. -/
noncomputable def rowIntegral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] :
    rowIntegrableSubspace μ →L[ℝ] ℝ :=
  (rowIntegralLinear μ).mkContinuous (μ.real univ) (by
    intro f
    change ‖∫ x, f.val x ∂μ‖ ≤ μ.real univ * ‖(f : BoundedFields α)‖
    have h := norm_integral_le_of_norm_le_const (μ := μ)
      (Filter.Eventually.of_forall (fun x =>
        lp.norm_apply_le_norm ENNReal.top_ne_zero f.val x))
    simpa only [mul_comm] using h)

/-- Graph node BNC09-04: the classical row integral
is bounded by the finite row mass on its natural integrable subspace. -/
theorem bnc0904_rowIntegral_norm {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] : ‖rowIntegral μ‖ ≤ μ.real univ := by
  unfold rowIntegral
  apply LinearMap.mkContinuous_norm_le
  exact measureReal_nonneg

/-- Graph node BNC09-04: classical finite positive row
integration admits a bounded linear extension to ALL bounded functions,
with no extra regularity hypothesis. This existence statement deliberately
does not identify a generalized extension with the source's ordinary integral. -/
theorem bnc0904_rowIntegral_extension {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] :
    ∃ L : BoundedFields α →L[ℝ] ℝ,
      (∀ f : rowIntegrableSubspace μ, L f.val = ∫ x, f.val x ∂μ) ∧
      ‖L‖ ≤ μ.real univ := by
  obtain ⟨L,hL,hnorm⟩ := exists_extension_norm_eq (rowIntegrableSubspace μ) (rowIntegral μ)
  refine ⟨L,?_,hnorm.trans_le (bnc0904_rowIntegral_norm μ)⟩
  intro f
  exact hL f

/-- Constant bounded fields in the sup-norm carrier of. -/
noncomputable def boundedConst {α : Type*} (c : ℝ) : BoundedFields α :=
  ⟨fun _ => c, memℓp_infty ⟨‖c‖, by rintro _ ⟨x,rfl⟩; exact le_rfl⟩⟩

/-- Graph node BNC09-04: a norm-preserving finite
positive row extension is positive on arbitrary bounded fields. -/
theorem bnc0904_rowExtension_positive {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (L : BoundedFields α →L[ℝ] ℝ)
    (hL : ∀ f : rowIntegrableSubspace μ, L f.val = ∫ x, f.val x ∂μ)
    (hn : ‖L‖ ≤ μ.real univ) (f : BoundedFields α) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ L f := by
  have hc (c : ℝ) : L (boundedConst (α := α) c) = μ.real univ*c := by
    have hi : (boundedConst (α := α) c) ∈ rowIntegrableSubspace μ := integrable_const c
    have h := hL ⟨boundedConst c,hi⟩
    simpa only [boundedConst, integral_const, smul_eq_mul] using h
  have hdiff : ‖boundedConst (α := α) ‖f‖ - f‖ ≤ ‖f‖ := by
    apply lp.norm_le_of_forall_le (norm_nonneg f)
    intro x
    change |‖f‖ - f x| ≤ ‖f‖
    have hfx : |f x| ≤ ‖f‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero f x
    have hle : f x ≤ ‖f‖ := (le_abs_self _).trans hfx
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith [hf x]
  have hvalue : L (boundedConst ‖f‖ - f) ≤ μ.real univ * ‖f‖ := by
    exact (le_abs_self _).trans ((L.le_opNorm _).trans
      (mul_le_mul hn hdiff (norm_nonneg _) measureReal_nonneg))
  rw [map_sub, hc] at hvalue
  linarith

/-- A chosen bounded linear extension of a classical finite row integral,
. It is explicitly a generalized integral on nonintegrable
inputs, and agrees with the classical integral whenever that exists. -/
noncomputable def rowFunctional {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] : BoundedFields α →L[ℝ] ℝ :=
  Classical.choose (bnc0904_rowIntegral_extension μ)

/-- Graph node BNC09-04: the generalized row agrees
with every integrable bounded input, not only continuous inputs. -/
theorem bnc0904_rowFunctional_integral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : BoundedFields α)
    (hf : Integrable (fun x => f x) μ) :
    rowFunctional μ f = ∫ x, f x ∂μ :=
  (Classical.choose_spec (bnc0904_rowIntegral_extension μ)).1 ⟨f,hf⟩

/-- Graph node BNC09-04: generalized rows retain
the exact mass bound needed for pointwise-to-operator norm transfer. -/
theorem bnc0904_rowFunctional_norm {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] : ‖rowFunctional μ‖ ≤ μ.real univ :=
  (Classical.choose_spec (bnc0904_rowIntegral_extension μ)).2

/-- Graph node BNC09-04: generalized positive rows
preserve pointwise inequalities on ALL bounded inputs. -/
theorem bnc0904_rowFunctional_mono {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {f g : BoundedFields α}
    (hfg : ∀ x, f x ≤ g x) : rowFunctional μ f ≤ rowFunctional μ g := by
  have hp := bnc0904_rowExtension_positive μ (rowFunctional μ)
    (Classical.choose_spec (bnc0904_rowIntegral_extension μ)).1
    (bnc0904_rowFunctional_norm μ) (g-f) (by intro x; exact sub_nonneg.mpr (hfg x))
  simpa only [map_sub, sub_nonneg] using hp

/-- Graph node BNC09-04: a positive extended row
obeys any integrable pointwise majorant, even for nonmeasurable inputs. -/
theorem bnc0904_rowFunctional_abs_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f g : BoundedFields α)
    (hg : Integrable (fun x => g x) μ) (hfg : ∀ x, |f x| ≤ g x) :
    |rowFunctional μ f| ≤ ∫ x, g x ∂μ := by
  apply abs_le.mpr
  constructor
  · have h := bnc0904_rowFunctional_mono μ (f := -g) (g := f)
      (fun x => (abs_le.mp (hfg x)).1)
    simpa only [map_neg, bnc0904_rowFunctional_integral μ g hg, neg_le] using h
  · have h := bnc0904_rowFunctional_mono μ (f := f) (g := g)
      (fun x => (abs_le.mp (hfg x)).2)
    simpa only [bnc0904_rowFunctional_integral μ g hg] using h

/-- Linear row assembly on the exact all-bounded-function carrier of
. The finite row measures encode characteristic kernels.
No measurable or continuous output condition is required on the index β. -/
noncomputable def rowOperatorLinear {α β : Type*} [MeasurableSpace α]
    (μ : β → Measure α) [∀ x, IsFiniteMeasure (μ x)]
    (K : ℝ) (hmass : ∀ x, (μ x).real univ ≤ K) :
    BoundedFields α →ₗ[ℝ] BoundedFields β where
  toFun := fun f => ⟨fun x => rowFunctional (μ x) f,
    memℓp_infty ⟨K*‖f‖, by
      rintro _ ⟨x,rfl⟩
      exact ((rowFunctional (μ x)).le_opNorm f).trans
        (mul_le_mul_of_nonneg_right ((bnc0904_rowFunctional_norm (μ x)).trans (hmass x))
          (norm_nonneg f))⟩⟩
  map_add' := by
    intro f g
    apply lp.ext
    funext x
    exact map_add (rowFunctional (μ x)) f g
  map_smul' := by
    intro c f
    apply lp.ext
    funext x
    exact map_smul (rowFunctional (μ x)) c f

/-- Bounded linear row assembly for finite positive transport kernels,
, acting on ALL bounded fields with the source sup norm. -/
noncomputable def rowOperator {α β : Type*} [MeasurableSpace α]
    (μ : β → Measure α) [∀ x, IsFiniteMeasure (μ x)]
    (K : ℝ) (hK : 0 ≤ K) (hmass : ∀ x, (μ x).real univ ≤ K) :
    BoundedFields α →L[ℝ] BoundedFields β :=
  (rowOperatorLinear μ K hmass).mkContinuous K (by
    intro f
    apply lp.norm_le_of_forall_le (mul_nonneg hK (norm_nonneg f))
    intro x
    exact ((rowFunctional (μ x)).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right ((bnc0904_rowFunctional_norm (μ x)).trans (hmass x))
        (norm_nonneg f)))

/-- Graph node BNC09-04: explicit evaluation of
an assembled generalized row operator. -/
theorem bnc0904_rowOperator_apply {α β : Type*} [MeasurableSpace α]
    (μ : β → Measure α) [∀ x, IsFiniteMeasure (μ x)]
    (K : ℝ) (hK : 0 ≤ K) (hmass : ∀ x, (μ x).real univ ≤ K)
    (f : BoundedFields α) (x : β) :
    rowOperator μ K hK hmass f x = rowFunctional (μ x) f := rfl

/-- Graph node BNC09-04: finite positive row
mass bounds yield the exact one-step operator norm bound on bounded fields. -/
theorem bnc0904_rowOperator_norm {α β : Type*} [MeasurableSpace α]
    (μ : β → Measure α) [∀ x, IsFiniteMeasure (μ x)]
    (K : ℝ) (hK : 0 ≤ K) (hmass : ∀ x, (μ x).real univ ≤ K) :
    ‖rowOperator μ K hK hmass‖ ≤ K := by
  unfold rowOperator
  exact LinearMap.mkContinuous_norm_le _ hK _

/-- Graph node BNC09-04: assembled generalized
rows agree with the actual integral on every row-integrable bounded input. -/
theorem bnc0904_rowOperator_integral {α β : Type*} [MeasurableSpace α]
    (μ : β → Measure α) [∀ x, IsFiniteMeasure (μ x)]
    (K : ℝ) (hK : 0 ≤ K) (hmass : ∀ x, (μ x).real univ ≤ K)
    (f : BoundedFields α) (x : β) (hf : Integrable (fun y => f y) (μ x)) :
    rowOperator μ K hK hmass f x = ∫ y, f y ∂(μ x) :=
  bnc0904_rowFunctional_integral (μ x) f hf

/-- Graph node BNC09-04: actual double row-mass
bounds transfer to composition operator norms on ALL bounded functions.
Only the scalar mass profile needs to be integrable; no Fubini theorem or
measurability premise is imposed on arbitrary operator inputs. This is the
norm-transfer lemma for positive row extensions, not a claimed evaluation
of the source geometric kernels. -/
theorem bnc0904_rowOperator_comp_norm {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace γ]
    (μ : β → Measure γ) (ν : γ → Measure α)
    [∀ x, IsFiniteMeasure (μ x)] [∀ y, IsFiniteMeasure (ν y)]
    {K N κ : ℝ} (hK : 0 ≤ K) (hN : 0 ≤ N) (hκ : 0 ≤ κ)
    (hm : ∀ x, (μ x).real univ ≤ K) (hn : ∀ y, (ν y).real univ ≤ N)
    (hprofile : ∀ x, Integrable (fun y => (ν y).real univ) (μ x))
    (htwo : ∀ x, (∫ y, (ν y).real univ ∂(μ x)) ≤ κ) :
    ‖(rowOperator μ K hK hm).comp (rowOperator ν N hN hn)‖ ≤ κ := by
  let P : BoundedFields γ := ⟨fun y => (ν y).real univ,
    memℓp_infty ⟨N,by
      rintro _ ⟨y,rfl⟩
      simpa only [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] using hn y⟩⟩
  apply bnc0904_boundedFields_opNorm _ hκ
  intro f x
  have hg : Integrable (fun y => (‖f‖ • P) y) (μ x) :=
    (hprofile x).const_mul ‖f‖
  have hmaj : ∀ y, |rowOperator ν N hN hn f y| ≤ (‖f‖ • P) y := by
    intro y
    have h := ((rowFunctional (ν y)).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (bnc0904_rowFunctional_norm (ν y)) (norm_nonneg f))
    simpa only [bnc0904_rowOperator_apply, P, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, Real.norm_eq_abs, mul_comm] using h
  have h := bnc0904_rowFunctional_abs_le (μ x) (rowOperator ν N hN hn f) (‖f‖ • P) hg hmaj
  change |rowFunctional (μ x) (rowOperator ν N hN hn f)| ≤ κ*‖f‖
  calc
    _ ≤ ∫ y, (‖f‖ • P) y ∂(μ x) := h
    _ = ‖f‖ * (∫ y, (ν y).real univ ∂(μ x)) := integral_const_mul _ _
    _ ≤ κ*‖f‖ := by nlinarith [htwo x, norm_nonneg f]

end CriticalCollapse.Bnc04c
