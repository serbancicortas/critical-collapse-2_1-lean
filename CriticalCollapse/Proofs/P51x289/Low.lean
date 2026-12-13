module

public import CriticalCollapse.Proofs.Cm232.Calculus
public import CriticalCollapse.Proofs.Gt18p.WeightedSchwarz

@[expose] public section
namespace CriticalCollapse.P51x289
open Set MeasureTheory

/-- Graph node P:main-proposition-exterior-region#difference-pointwise-low
(L2263–2266): the one-dimensional Cauchy–Schwarz step, including V=0.
All regularity and derivatives are within the closed integration interval. -/
theorem primitive_bound_of_square_integral {f g : ℝ → ℝ} {V A : ℝ}
    (hV : 0 ≤ V) (hA : 0 ≤ A)
    (hf : ContinuousOn f (Icc 0 V)) (hg : ContinuousOn g (Icc 0 V))
    (hd : ∀ t ∈ Icc 0 V, HasDerivWithinAt f (g t) (Icc 0 V) t)
    (hzero : f 0 = 0) (henergy : (∫ t in 0..V, (g t)^2) ≤ A^2*V^2) :
    |f V| ≤ A * V^(3/2 : ℝ) := by
  have hFTC : (∫ t in 0..V, g t) = f V := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hV hf
      (fun t ht => (hd t ⟨ht.1.le,ht.2.le⟩).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)) (hg.intervalIntegrable_of_Icc hV), hzero, sub_zero]
  have hCS := Gt18p.interval_weighted_integral_sq_le hV
    (r := fun _ => 1) continuousOn_const hg (fun _ _ => by norm_num)
  simp only [one_mul,inv_one,intervalIntegral.integral_const,sub_zero,
    smul_eq_mul,mul_one,hFTC] at hCS
  have hpow : (V^(3/2 : ℝ))^2 = V^3 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hV]
    norm_num
  have hnonneg : 0 ≤ A*V^(3/2 : ℝ) := by positivity
  have hbound := mul_le_mul_of_nonneg_left henergy hV
  nlinarith [sq_abs (f V),abs_nonneg (f V)]

/-- Graph node P:main-proposition-exterior-region#difference-pointwise-low
(main-2026-12-04.tex L2263–2266): the literal A4 difference bound and
vanishing jets give the printed pointwise estimate with coefficient one.
The nonnegative bulk term is retained in the premise and discarded in the proof. -/
theorem mainPropositionExteriorRegion_differencePointwiseLow_of_a4
    {k : ℕ} {uIn ε V₀ χ w η₄ : ℝ} {Φ : ℝ × ℝ → ℝ}
    (hε : 0 < ε) (_hV₀ : 0 < V₀)
    (hD : UniqueDiffOn ℝ (Icc uIn (-ε) ×ˢ Icc 0 V₀))
    (hΦ : ContDiffOn ℝ k Φ (Icc uIn (-ε) ×ˢ Icc 0 V₀))
    (hzero : ∀ u ∈ Icc uIn (-ε), ∀ i ≤ k,
      ((partialV (Icc uIn (-ε) ×ˢ Icc 0 V₀))^[i] Φ) (u,0) = 0)
    (hA4 : ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 V₀, ∀ i : ℕ, i+1 ≤ k →
      (∫ t in 0..V, (((partialV (Icc uIn (-ε) ×ˢ Icc 0 V₀))^[i+1] Φ) (u,t))^2) +
        (∫ s in u..(-ε), ∫ t in 0..V,
          |s|⁻¹ * (((partialV (Icc uIn (-ε) ×ˢ Icc 0 V₀))^[i+1] Φ) (s,t))^2) ≤
        ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) :
    ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 V₀, ∀ i : ℕ, i+1 ≤ k →
      |((partialV (Icc uIn (-ε) ×ˢ Icc 0 V₀))^[i] Φ) (u,V)| ≤
        ε^χ*V^(3/2 : ℝ)*|u|^((i:ℝ)*w+η₄) := by
  intro u hu V hV i hi
  let D := Icc uIn (-ε) ×ˢ Icc 0 V₀
  let f := fun t => ((partialV D)^[i] Φ) (u,t)
  let g := fun t => ((partialV D)^[i+1] Φ) (u,t)
  have hfi : ContDiffOn ℝ 1 ((partialV D)^[i] Φ) D :=
    Calc.contDiffOn_iterate_partialV hD i 1
      (hΦ.of_le (by exact_mod_cast (show 1+i ≤ k by omega)))
  have hgi : ContinuousOn ((partialV D)^[i+1] Φ) D :=
    (Calc.contDiffOn_iterate_partialV hD (i+1) 0
      (hΦ.of_le (by exact_mod_cast (show 0+(i+1) ≤ k by omega)))).continuousOn
  have hmap : MapsTo (fun t => (u,t)) (Icc 0 V) D :=
    fun t ht => ⟨hu,ht.1,ht.2.trans hV.2⟩
  have hf : ContinuousOn f (Icc 0 V) := hfi.continuousOn.comp
    (continuousOn_const.prodMk continuousOn_id) hmap
  have hg : ContinuousOn g (Icc 0 V) := hgi.comp
    (continuousOn_const.prodMk continuousOn_id) hmap
  have hd : ∀ t ∈ Icc 0 V, HasDerivWithinAt f (g t) (Icc 0 V) t := by
    intro t ht
    have hh := Calc.hasDerivWithinAt_slice_partialV (p := (u,t)) hu
      (hfi.differentiableOn one_ne_zero (u,t) (hmap ht))
    have he : partialV D ((partialV D)^[i] Φ) (u,t) = g t := by
      simp only [g, Function.iterate_succ_apply']
    rw [he] at hh
    exact hh.mono (Icc_subset_Icc le_rfl hV.2)
  have hbulk' : 0 ≤ (∫ s in u..(-ε), ∫ t in 0..V,
      |s|⁻¹ * (((partialV D)^[i+1] Φ) (s,t))^2) := by
    apply intervalIntegral.integral_nonneg hu.2
    intro s hs
    exact intervalIntegral.integral_nonneg hV.1
      (fun t ht => mul_nonneg (inv_nonneg.mpr (abs_nonneg s)) (sq_nonneg _))
  have he : ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄) =
      (ε^χ*|u|^((i:ℝ)*w+η₄))^2*V^2 := by
    rw [show 2*χ = χ*2 by ring, Real.rpow_mul hε.le, Real.rpow_two,
      show 2*(i:ℝ)*w+2*η₄ = ((i:ℝ)*w+η₄)*2 by ring,
      Real.rpow_mul (abs_nonneg u), Real.rpow_two]
    ring
  have henergy : (∫ t in 0..V, (g t)^2) ≤
      (ε^χ*|u|^((i:ℝ)*w+η₄))^2*V^2 := by
    have hh := hA4 u hu V hV i hi
    rw [he] at hh
    exact le_trans (le_add_of_nonneg_right hbulk') hh
  have h := primitive_bound_of_square_integral hV.1
    (A := ε^χ*|u|^((i:ℝ)*w+η₄)) (by positivity) hf hg hd
    (hzero u hu i (by omega)) henergy
  simpa only [f,mul_assoc,mul_left_comm,mul_comm] using h

end CriticalCollapse.P51x289
