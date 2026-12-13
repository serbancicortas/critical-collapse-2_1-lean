module

public import Mathlib
public import CriticalCollapse.Proofs.Ext.Gronwall

@[expose] public section

namespace CriticalCollapse.W3V3

open Set MeasureTheory intervalIntegral Filter Topology

/-- Primitive of the scalar coefficient, used to construct the parameter-dependent
linear Volterra solution in. -/
noncomputable def coefficientPrimitive (a : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ s in 0..p.1, a (s, p.2)

/-- Scalar parameter-dependent linear Volterra solution,
with initial value `y₀` and forcing `g`. -/
noncomputable def linearVolterraSolution (a g : ℝ × ℝ → ℝ) (y₀ : ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  Real.exp (coefficientPrimitive a p) * (y₀ p.2 + ∫ s in 0..p.1,
    Real.exp (-coefficientPrimitive a (s, p.2)) * g (s, p.2))

/-- Graph node EXT:linear-volterra-param, scalar construction used at: a continuous coefficient has a jointly continuous primitive. -/
theorem continuous_coefficientPrimitive {a : ℝ × ℝ → ℝ} (ha : Continuous a) :
    Continuous (coefficientPrimitive a) := by
  apply continuous_parametric_intervalIntegral_of_continuous
    (f := fun p : ℝ × ℝ => fun s : ℝ => a (s, p.2)) _ continuous_fst
  exact ha.comp (continuous_snd.prodMk continuous_fst.snd)

/-- Graph node EXT:linear-volterra-param: the scalar
solution constructed from continuous data is jointly continuous. -/
theorem continuous_linearVolterraSolution {a g : ℝ × ℝ → ℝ} {y₀ : ℝ → ℝ}
    (ha : Continuous a) (hg : Continuous g) (hy : Continuous y₀) :
    Continuous (linearVolterraSolution a g y₀) := by
  have hA := continuous_coefficientPrimitive ha
  have hF : Continuous (fun p : ℝ × ℝ =>
      Real.exp (-coefficientPrimitive a p) * g p) := hA.neg.rexp.mul hg
  have hI := continuous_parametric_intervalIntegral_of_continuous (μ := volume) (a₀ := 0)
    (f := fun p : ℝ × ℝ => fun s : ℝ =>
      Real.exp (-coefficientPrimitive a (s, p.2)) * g (s, p.2))
    (hF.comp (continuous_snd.prodMk continuous_fst.snd)) continuous_fst
  exact hA.rexp.mul ((hy.comp continuous_snd).add hI)

/-- Graph node EXT:linear-volterra-param: the scalar
solution has the prescribed time derivative, with the parameter fixed. -/
theorem hasDerivAt_linearVolterraSolution {a g : ℝ × ℝ → ℝ} {y₀ : ℝ → ℝ}
    (ha : Continuous a) (hg : Continuous g) (u v : ℝ) :
    HasDerivAt (fun t => linearVolterraSolution a g y₀ (t, v))
      (a (u, v) * linearVolterraSolution a g y₀ (u, v) + g (u, v)) u := by
  have hac : Continuous (fun t => a (t, v)) :=
    ha.comp (continuous_id.prodMk continuous_const)
  have hA : HasDerivAt (fun t => coefficientPrimitive a (t, v)) (a (u, v)) u :=
    integral_hasDerivAt_right (hac.intervalIntegrable 0 u)
      hac.aestronglyMeasurable.stronglyMeasurableAtFilter hac.continuousAt
  have hFc : Continuous (fun t => Real.exp (-coefficientPrimitive a (t, v)) * g (t, v)) :=
    (((continuous_coefficientPrimitive ha).comp
      (continuous_id.prodMk continuous_const)).neg.rexp).mul
        (hg.comp (continuous_id.prodMk continuous_const))
  have hI := integral_hasDerivAt_right (hFc.intervalIntegrable 0 u)
    hFc.aestronglyMeasurable.stronglyMeasurableAtFilter hFc.continuousAt
  have hd := hA.exp.mul (hI.const_add (y₀ v))
  convert hd using 1
  · rfl
  · dsimp [linearVolterraSolution]
    have he : Real.exp (coefficientPrimitive a (u, v)) *
        Real.exp (-coefficientPrimitive a (u, v)) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith only [congrArg (fun x : ℝ => x * g (u,v)) he]

/-- Graph node EXT:linear-volterra-param: the scalar
construction satisfies the full linear Volterra equation. -/
theorem linearVolterraSolution_equation {a g : ℝ × ℝ → ℝ} {y₀ : ℝ → ℝ}
    (ha : Continuous a) (hg : Continuous g) (hy : Continuous y₀) (u v : ℝ) :
    linearVolterraSolution a g y₀ (u, v) = y₀ v + ∫ s in 0..u,
      (a (s, v) * linearVolterraSolution a g y₀ (s, v) + g (s, v)) := by
  have hW : Continuous (fun s => linearVolterraSolution a g y₀ (s, v)) :=
    (continuous_linearVolterraSolution ha hg hy).comp
      (continuous_id.prodMk continuous_const)
  have hF : Continuous (fun s => a (s, v) * linearVolterraSolution a g y₀ (s, v) +
      g (s, v)) :=
    ((ha.comp (continuous_id.prodMk continuous_const)).mul hW).add
      (hg.comp (continuous_id.prodMk continuous_const))
  have hFTC := integral_eq_sub_of_hasDerivAt
    (fun s _ => hasDerivAt_linearVolterraSolution ha hg s v) (hF.intervalIntegrable 0 u)
  have h0 : linearVolterraSolution a g y₀ (0, v) = y₀ v := by
    simp [linearVolterraSolution, coefficientPrimitive]
  rw [h0] at hFTC
  linarith

/-- Projection of a real point to a closed interval. Used only to extend
continuous coefficients in the box of. -/
def intervalClamp (lo hi x : ℝ) : ℝ := max lo (min hi x)

/-- Graph node EXT:linear-volterra-param: clamping
has image in the interval. -/
theorem intervalClamp_mem {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) :
    intervalClamp lo hi x ∈ Icc lo hi := by
  exact ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

/-- Graph node EXT:linear-volterra-param: clamping
fixes every point of the interval. -/
theorem intervalClamp_eq {lo hi x : ℝ} (hx : x ∈ Icc lo hi) :
    intervalClamp lo hi x = x := by
  simp [intervalClamp, min_eq_right hx.2, max_eq_right hx.1]

/-- Graph node EXT:linear-volterra-param: a
continuous coefficient on the closed box has a continuous global extension. -/
theorem box_continuous_extension {U lo hi : ℝ} (hU : 0 ≤ U) (hV : lo ≤ hi)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (Icc 0 U ×ˢ Icc lo hi)) :
    ∃ F : ℝ × ℝ → ℝ, Continuous F ∧ EqOn F f (Icc 0 U ×ˢ Icc lo hi) := by
  let c : ℝ × ℝ → ℝ × ℝ := fun p =>
    (intervalClamp 0 U p.1, intervalClamp lo hi p.2)
  have hc : Continuous c := by
    dsimp [c, intervalClamp]
    fun_prop
  have hcm : ∀ p, c p ∈ Icc 0 U ×ˢ Icc lo hi := fun p =>
    ⟨intervalClamp_mem hU p.1, intervalClamp_mem hV p.2⟩
  refine ⟨f ∘ c, hf.comp_continuous hc hcm, ?_⟩
  intro p hp
  simp [c, intervalClamp_eq hp.1, intervalClamp_eq hp.2]

/-- Graph node EXT:linear-volterra-param, scalar case needed for: existence on the full closed box, joint continuity, and one-sided
within-interval time derivatives. No differentiability of the coefficients is needed. -/
theorem exists_linearVolterra_closedBox {U lo hi : ℝ} (hU : 0 ≤ U) (hV : lo ≤ hi)
    {a g : ℝ × ℝ → ℝ} {y₀ : ℝ → ℝ}
    (ha : ContinuousOn a (Icc 0 U ×ˢ Icc lo hi))
    (hg : ContinuousOn g (Icc 0 U ×ˢ Icc lo hi))
    (hy : ContinuousOn y₀ (Icc lo hi)) :
    ∃ W : ℝ × ℝ → ℝ, ContinuousOn W (Icc 0 U ×ˢ Icc lo hi) ∧
      (∀ u ∈ Icc 0 U, ∀ v ∈ Icc lo hi,
        W (u,v) = y₀ v + ∫ s in 0..u, (a (s,v) * W (s,v) + g (s,v))) ∧
      ∀ u ∈ Icc 0 U, ∀ v ∈ Icc lo hi,
        HasDerivWithinAt (fun t => W (t,v)) (a (u,v) * W (u,v) + g (u,v)) (Icc 0 U) u := by
  obtain ⟨A, hA, hAe⟩ := box_continuous_extension hU hV ha
  obtain ⟨G, hG, hGe⟩ := box_continuous_extension hU hV hg
  let Y : ℝ → ℝ := fun v => y₀ (intervalClamp lo hi v)
  have hY : Continuous Y := by
    exact hy.comp_continuous (by unfold intervalClamp; fun_prop)
      (intervalClamp_mem hV)
  have hYe : ∀ v ∈ Icc lo hi, Y v = y₀ v := by
    intro v hv
    simp [Y, intervalClamp_eq hv]
  refine ⟨linearVolterraSolution A G Y,
    (continuous_linearVolterraSolution hA hG hY).continuousOn, ?_, ?_⟩
  · intro u hu v hv
    rw [linearVolterraSolution_equation hA hG hY u v, hYe v hv]
    congr 1
    apply integral_congr
    intro s hs
    have hsU : s ∈ Icc 0 U := by
      rw [uIcc_of_le hu.1] at hs
      exact ⟨hs.1, hs.2.trans hu.2⟩
    dsimp only
    rw [hAe ⟨hsU,hv⟩, hGe ⟨hsU,hv⟩]
  · intro u hu v hv
    have hd := (hasDerivAt_linearVolterraSolution hA hG u v (y₀ := Y)).hasDerivWithinAt (s := Icc 0 U)
    rw [hAe ⟨hu,hv⟩, hGe ⟨hu,hv⟩] at hd
    exact hd

end CriticalCollapse.W3V3
