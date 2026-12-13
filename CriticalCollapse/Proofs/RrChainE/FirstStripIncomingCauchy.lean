module

public import CriticalCollapse.Proofs.RrChainE.FirstStripEnergy

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set MeasureTheory

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.8, (q2) and (q3)).
Cauchy–Schwarz on each incoming slice spends the scalar bootstrap
once, leaving an outgoing integral of the square root of the
weighted forcing norm. -/
theorem rr64c1_incomingForcingSlice {u b a : ℝ} (hub : u ≤ b) (hb : b < 0)
    {Q force : ℝ → ℝ} (hQ : ContinuousOn Q (Icc u b))
    (hForce : ContinuousOn force (Icc u b)) :
    (∫ x in u..b, |x|^a*|Q x| * |force x|) ≤
      Real.sqrt (∫ x in u..b, |x|^a*(Q x)^2) *
      Real.sqrt (∫ x in u..b, |x|^a*(force x)^2) := by
  let μ : Measure ℝ := volume.restrict (Icc u b)
  let weight : ℝ → ℝ := fun x => Real.sqrt (|x|^a)
  let f : ℝ → ℝ := fun x => weight x*Q x
  let g : ℝ → ℝ := fun x => weight x*force x
  have hWeight : ContinuousOn weight (Icc u b) :=
    Real.continuous_sqrt.comp_continuousOn
      (continuous_abs.continuousOn.rpow_const
        (fun x hx => Or.inl (abs_pos.mpr (hx.2.trans_lt hb).ne).ne'))
  have hf : ContinuousOn f (Icc u b) := hWeight.mul hQ
  have hg : ContinuousOn g (Icc u b) := hWeight.mul hForce
  have hf2 : Integrable (fun x => (f x)^2) μ := (hf.pow 2).integrableOn_compact isCompact_Icc
  have hg2 : Integrable (fun x => (g x)^2) μ := (hg.pow 2).integrableOn_compact isCompact_Icc
  have hfp : MemLp f 2 μ :=
    (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable measurableSet_Icc)).2 hf2
  have hgp : MemLp g 2 μ :=
    (memLp_two_iff_integrable_sq (hg.aestronglyMeasurable measurableSet_Icc)).2 hg2
  have hCS := integral_mul_norm_le_Lp_mul_Lq
    (μ := μ) (p := (2 : ℝ)) (q := (2 : ℝ))
    (by norm_num [Real.holderConjugate_iff]) (by simpa using hfp) (by simpa using hgp)
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at hCS
  change (∫ x in Icc u b, |f x| * |g x|) ≤
    Real.sqrt (∫ x in Icc u b, (f x)^2) * Real.sqrt (∫ x in Icc u b, (g x)^2) at hCS
  have hProduct (x : ℝ) :
      |f x| * |g x| = |x|^a*|Q x| * |force x| := by
    simp only [f,g,abs_mul,abs_of_nonneg (show 0 ≤ weight x from Real.sqrt_nonneg _)]
    have hs : (weight x)^2 = |x|^a := Real.sq_sqrt (by positivity)
    linear_combination (|Q x| * |force x|)*hs
  have hSquare (x z : ℝ) : (weight x*z)^2 = |x|^a*z^2 := by
    rw [mul_pow, show (weight x)^2 = |x|^a from Real.sq_sqrt (by positivity)]
  simpa only [intervalIntegral.integral_of_le hub, ← integral_Icc_eq_integral_Ioc,
    hProduct, f, g, hSquare] using hCS

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.8, (q2) and (q3)).
The incoming energy bound is uniform over outgoing slices, so the
coefficient and cutoff power factor out of the forcing integral. -/
theorem rr64c1_incomingForcingBulk {u A B a U eps M d : ℝ}
    {uCurve : ℝ → ℝ} {Q force : ℝ × ℝ → ℝ}
    (hAB : A ≤ B) (hU : 0 < U) (hM : 0 ≤ M)
    (hSlice : ∀ y ∈ Icc A B, u ≤ uCurve y ∧ uCurve y < 0)
    (hQ : ∀ y ∈ Icc A B, ContinuousOn (fun x => Q (x,y)) (Icc u (uCurve y)))
    (hForce : ∀ y ∈ Icc A B, ContinuousOn (fun x => force (x,y)) (Icc u (uCurve y)))
    (hEnergy : ∀ y ∈ Icc A B, (∫ x in u..uCurve y, |x|^a*(Q (x,y))^2) ≤ M*eps^2*U^d)
    (hBulk : IntervalIntegrable
      (fun y => ∫ x in u..uCurve y, |x|^a*|Q (x,y)| * |force (x,y)|) volume A B)
    (hNorm : IntervalIntegrable
      (fun y => Real.sqrt (∫ x in u..uCurve y, |x|^a*(force (x,y))^2)) volume A B) :
    (∫ y in A..B, ∫ x in u..uCurve y, |x|^a*|Q (x,y)| * |force (x,y)|) ≤
      Real.sqrt M*|eps| *U^(d/2) *
        (∫ y in A..B, Real.sqrt (∫ x in u..uCurve y, |x|^a*(force (x,y))^2)) := by
  have hRoot : Real.sqrt (M*eps^2*U^d) = Real.sqrt M*|eps| *U^(d/2) := by
    rw [Real.sqrt_mul (show 0 ≤ M*eps^2 by positivity), Real.sqrt_mul hM,
      Real.sqrt_sq_eq_abs, Real.sqrt_eq_rpow (U^d), ← Real.rpow_mul hU.le]
    congr 2
    ring
  rw [← hRoot, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hAB hBulk (hNorm.const_mul _)
  intro y hy
  exact (rr64c1_incomingForcingSlice (hSlice y hy).1 (hSlice y hy).2 (hQ y hy) (hForce y hy)).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hEnergy y hy)) (Real.sqrt_nonneg _))

end CriticalCollapse.RrChainE
