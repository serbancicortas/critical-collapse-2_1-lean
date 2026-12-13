module

public import CriticalCollapse.Proofs.Mgp282.WeakZero
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set MeasureTheory
open scoped Topology

/-- MASS-GAP L634: the time primitive subtracted from the transported
continuous field before mollification. -/
noncomputable def timePrimitive (a : ℝ) (h : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => ∫ t in a..p.1, h (t,p.2)

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L634): the time primitive
of a jointly continuous field is jointly continuous. -/
lemma timePrimitive_continuous {h : ℝ × ℝ → ℝ} (hh : Continuous h) (a : ℝ) :
    Continuous (timePrimitive a h) := by
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun p : ℝ × ℝ => fun t => h (t,p.2)) (by fun_prop) continuous_fst

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L634): the time primitive
has the prescribed classical derivative on each time section. -/
lemma timePrimitive_hasDeriv {h : ℝ × ℝ → ℝ} (hh : Continuous h) (a s x : ℝ) :
    HasDerivAt (fun t => timePrimitive a h (t,x)) (h (s,x)) s := by
  have hc : Continuous (fun t => h (t,x)) := hh.comp (continuous_id.prodMk continuous_const)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L634): integration by parts
identifies the weak time derivative of the continuous time primitive.
No differentiability in the generator label is assumed. -/
lemma timePrimitive_weak {h : ℝ × ℝ → ℝ} (hh : Continuous h) (a : ℝ)
    {τ : ℝ × ℝ → ℝ} (hτ : ContDiff ℝ (⊤ : ℕ∞) τ) (hs : HasCompactSupport τ) :
    (∫ q, timePrimitive a h q * fderiv ℝ τ q (1,0)) = -(∫ q, h q * τ q) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hc := timePrimitive_continuous hh a
  have hdτ : Continuous (fun q => fderiv ℝ τ q (1,0)) :=
    (hτ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsτ : HasCompactSupport (fun q => fderiv ℝ τ q (1,0)) :=
    hs.isCompact.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_fderiv_apply_subset ℝ (1,0))
  have hi1 : Integrable (fun q => h q * τ q) := (hh.mul hτ.continuous).integrable_of_hasCompactSupport
    hs.mul_left
  have hi2 : Integrable (fun q => timePrimitive a h q * fderiv ℝ τ q (1,0)) :=
    (hc.mul hdτ).integrable_of_hasCompactSupport hsτ.mul_left
  have hi0 : Integrable (fun q => timePrimitive a h q * τ q) :=
    (hc.mul hτ.continuous).integrable_of_hasCompactSupport hs.mul_left
  apply integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (v := (1,0)) (B := ContinuousLinearMap.mul ℝ ℝ) hi1 hi2 hi0
  · intro q _
    have hd := (timePrimitive_hasDeriv hh a (q.1 + 0) q.2).comp 0
      ((hasDerivAt_const 0 q.1).add (hasDerivAt_id 0))
    convert! hd using 1; simp [HasLineDerivAt, timePrimitive, Function.comp_def]
  · intro q _
    exact (hτ.differentiable (by simp) q).hasFDerivAt.hasLineDerivAt (1,0)

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L634–635): a continuous weak
transport solution has the exact integrated identity on each time section.
The continuous functions here are global extensions of their values on a
compact flow neighborhood; the weak identity is only assumed on U. -/
lemma weak_transport_integrated {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {g h : ℝ × ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    (hw : ∀ τ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) τ → HasCompactSupport τ →
      tsupport τ ⊆ U → -(∫ q, g q * fderiv ℝ τ q (1,0)) = ∫ q, h q * τ q)
    {a b x : ℝ} (hab : a ≤ b) (hseg : ∀ s ∈ Icc a b, (s,x) ∈ U) :
    g (b,x) - g (a,x) = ∫ t in a..b, h (t,x) := by
  let K := fun p => g p - timePrimitive a h p
  have hK : Continuous K := hg.sub (timePrimitive_continuous hh a)
  have hKw : ∀ τ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) τ → HasCompactSupport τ →
      tsupport τ ⊆ U → (∫ q, K q * fderiv ℝ τ q (1,0)) = 0 := by
    intro τ hτ hs ht
    have hdτ : Continuous (fun q => fderiv ℝ τ q (1,0)) :=
      (hτ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hsτ : HasCompactSupport (fun q => fderiv ℝ τ q (1,0)) :=
      hs.isCompact.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_fderiv_apply_subset ℝ (1,0))
    have hig : Integrable (fun q => g q * fderiv ℝ τ q (1,0)) :=
      (hg.mul hdτ).integrable_of_hasCompactSupport hsτ.mul_left
    have hiP : Integrable (fun q => timePrimitive a h q * fderiv ℝ τ q (1,0)) :=
      ((timePrimitive_continuous hh a).mul hdτ).integrable_of_hasCompactSupport hsτ.mul_left
    have he := hw τ hτ hs ht
    have hp := timePrimitive_weak hh a hτ hs
    change (∫ q, (g q - timePrimitive a h q) * fderiv ℝ τ q (1,0)) = 0
    simp_rw [sub_mul]
    rw [integral_sub hig hiP]
    linarith only [he,hp]
  have he := weak_zero_section_const hU hK hKw hab hseg
  simp only [K, timePrimitive, intervalIntegral.integral_same, sub_zero] at he
  linarith only [he]

end CriticalCollapse.Mgp282
