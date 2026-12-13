module

public import CriticalCollapse.Proofs.Prio12.FirstStripClosedCurveTraces
public import CriticalCollapse.Proofs.Rii283.CurveCalculus
public import CriticalCollapse.Proofs.Rii283.CurveInputs

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set

/-- Graph node RR-64-B1 (RR64B-CLOSE §3.1). The weighted numerical
inputs for the approximate scalar follow from the finite matching-curve
rows in the ambient solution. The bound A is a standing data constant. -/
theorem rr64b1_finiteTraceWeights {d Λ uIn t A : ℝ}
    (hΛ : Λ < 0) (ha : 0 < d^2) (ha₁ : d^2 < 1)
    (hIn : uIn < t) (ht : t < 0) (hIn₁ : -1 ≤ uIn) (hA : 0 ≤ A)
    {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D) (hφ : ContDiffOn ℝ 2 φ D) :
    let v := vCurve d Λ
    let θ := fun y => Real.sqrt (r (uCurve d Λ y,y)) *
      partialV D φ (uCurve d Λ y,y)/partialV D r (uCurve d Λ y,y)
    let ψ := fun u => φ (u,v u)
    let α := alphaC d
    (∀ u ∈ Icc uIn t, let p := (u,v u)
      p ∈ D ∧ u ≤ v u ∧ 0 < r p ∧ 1/4 ≤ partialV D r p ∧
      |partialU D φ p-(-d/u)*(1-Real.sqrt (p.2/u))| ≤ A*|u|^(1-α+α/(2*d^2)) ∧
      |partialV D φ p-d/(|p.2|+Real.sqrt (u*p.2))| ≤ A*|u|^(1-α) ∧
      abs (θ (v u)^2*partialV D r p-d^2/|p.2|) ≤ A*(|u|^(2-α)*|p.2|^(-1:ℝ))) →
    ContDiffOn ℝ 1 θ (Icc (v uIn) (v t)) ∧ ContDiffOn ℝ 2 ψ (Icc uIn t) ∧
    (∀ y ∈ Icc (v uIn) (v t), |θ y| ≤ 2*Real.sqrt (1+A)*|y|^(-(1/2):ℝ)) ∧
    ∀ u ∈ Icc uIn t, |derivWithin ψ (Icc uIn t) u| ≤ 4*(1+A)*|u|⁻¹ := by
  intro v θ ψ α hRows
  have hd := sq_pos_iff.mp ha
  have hα : α ≤ 2 := by
    change d^2*(d^2+1) ≤ 2
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha₁.le) (show 0 ≤ d^2+2 by positivity)]
  have hα₀ : 0 ≤ α := by dsimp only [α,alphaC]; positivity
  let K := Riid288.curveK d Λ
  have hK : 0 < K := Riid288.curveK_pos d hΛ
  have hv (u : ℝ) : v u = -(K*|u|^(d^2+2)) := Riid288.vCurve_eq ha u
  have hvneg {u : ℝ} (hu : u < 0) : v u < 0 := by
    rw [hv]
    exact neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _))
  have hvmono : StrictMonoOn v (Iio 0) := by
    intro x hx y hy hxy
    rw [hv,hv,abs_of_neg hx,abs_of_neg hy]
    exact neg_lt_neg (mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow (neg_nonneg.mpr hy.le) (neg_lt_neg hxy) (by positivity)) hK)
  have hMap (u : ℝ) (hu : u ∈ Icc uIn t) : (u,v u) ∈ D := (hRows u hu).1
  have hθ := (Prio12.rr64A_closedCurveTraces hd hΛ hIn.le ht hD hr hφ (fun u hu =>
    ⟨hMap u hu,(hRows u hu).2.2.1, (by norm_num : (0:ℝ) < 1/4).trans_le
      (hRows u hu).2.2.2.1⟩)).1
  have hv₂ : ContDiffOn ℝ 2 v (Icc uIn t) := by
    have hNeg : ContDiffOn ℝ 2 (fun u : ℝ => -u) (Icc uIn t) := contDiffOn_id.neg
    have hPower : ContDiffOn ℝ 2 (fun u : ℝ => (-u)^(d^2+2)) (Icc uIn t) :=
      hNeg.rpow_const_of_ne (fun u hu => (neg_pos.mpr (hu.2.trans_lt ht)).ne')
    have hAux : ContDiffOn ℝ 2 (fun u : ℝ => -(K*(-u)^(d^2+2))) (Icc uIn t) :=
      (contDiffOn_const.mul hPower).neg
    apply hAux.congr
    intro u hu
    rw [hv,abs_of_neg (hu.2.trans_lt ht)]
  refine ⟨hθ,hφ.comp (contDiffOn_id.prodMk hv₂) hMap,?_,?_⟩
  · intro y hy
    have hy₀ := hy.2.trans_lt (hvneg ht)
    let u := uCurve d Λ y
    have hu₀ : u < 0 := by
      change uCurve d Λ y < 0
      rw [Riid288.uCurve_eq ha hΛ]
      exact neg_neg_of_pos (mul_pos (Real.rpow_pos_of_pos hK _)
        (Real.rpow_pos_of_pos (abs_pos.mpr hy₀.ne) _))
    have hEq : v u = y := Riid288.vCurve_uCurve ha hΛ hy₀
    have hu : u ∈ Icc uIn t := by
      constructor
      · by_contra! h
        exact (not_lt_of_ge hy.1) (hEq ▸ hvmono hu₀ (hIn.trans ht) h)
      · by_contra! h
        exact (not_lt_of_ge hy.2) (hEq ▸ hvmono ht hu₀ h)
    have hX : |u| ≤ 1 := by rw [abs_of_neg hu₀]; linarith only [hIn₁,hu.1]
    have hY := abs_pos.mpr hy₀.ne
    have hβ : |u|^(2-α) ≤ 1 := Real.rpow_le_one (abs_nonneg u) hX (sub_nonneg.mpr hα)
    have hν : 1/4 ≤ partialV D r (u,v u) := (hRows u hu).2.2.2.1
    rw [hEq] at hν
    have H := (abs_le.mp (hRows u hu).2.2.2.2.2.2).2
    simp only [hEq,Real.rpow_neg_one] at H
    have hUpper : θ y^2*partialV D r (u,y) ≤ (1+A)*|y|⁻¹ := by
      have h1 : d^2/|y| ≤ |y|⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr hY.le) ha₁.le
      have h2 := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hA hβ) (inv_nonneg.mpr hY.le)
      nlinarith only [H,h1,h2]
    have hSq : θ y^2 ≤ 4*(1+A)*|y|⁻¹ := by
      nlinarith only [hUpper,mul_le_mul_of_nonneg_right hν (sq_nonneg (θ y))]
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    have hyPow : (|y|^(-(1/2):ℝ))^2 = |y|⁻¹ := by
      rw [← Real.rpow_mul_natCast hY.le,show (-(1/2):ℝ)*(2:ℕ) = -1 by norm_num,Real.rpow_neg_one]
    rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 1+A),hyPow]
    convert hSq using 1 <;> norm_num
  · intro u hu
    let p := (u,v u)
    let x := |u|
    let y := |v u|
    have hu₀ := hu.2.trans_lt ht
    have hv₀ := hvneg hu₀
    have hx : 0 < x := abs_pos.mpr hu₀.ne
    have hy : 0 < y := abs_pos.mpr hv₀.ne
    obtain ⟨_,huv,_,_,hU,hV,_⟩ := hRows u hu
    have hyx : y ≤ x := by dsimp only [x,y]; rw [abs_of_neg hu₀,abs_of_neg hv₀]; linarith
    have hx₁ : x ≤ 1 := by dsimp only [x]; rw [abs_of_neg hu₀]; linarith only [hIn₁,hu.1]
    have hRatio : v u/u = y/x := by dsimp only [y,x]; rw [abs_of_neg hv₀,abs_of_neg hu₀,neg_div_neg_eq]
    have hs : Real.sqrt (v u/u) ≤ 1 := by
      rw [hRatio]
      exact (Real.sqrt_le_one).mpr ((div_le_one hx).mpr hyx)
    have hdabs : |d| ≤ 1 := by nlinarith only [sq_abs d,ha₁,abs_nonneg d]
    have hDu : |partialU D φ p| ≤ (1+A)*x⁻¹ := by
      have h0 : |(-d/u)*(1-Real.sqrt (v u/u))| ≤ x⁻¹ := by
        rw [abs_mul,abs_div,abs_neg,abs_of_nonneg (sub_nonneg.mpr hs),div_eq_mul_inv]
        apply (mul_le_of_le_one_right (by positivity) (by linarith [Real.sqrt_nonneg (v u/u)])).trans
        exact mul_le_of_le_one_left (inv_nonneg.mpr hx.le) hdabs
      have h1 : x^(1-α+α/(2*d^2)) ≤ x⁻¹ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_ge hx hx₁ (by
          linarith only [hα,div_nonneg hα₀ (by positivity : 0 ≤ 2*d^2)])
      calc
        _ ≤ |partialU D φ p-(-d/u)*(1-Real.sqrt (v u/u))| + |(-d/u)*(1-Real.sqrt (v u/u))| := by
          simpa only [sub_add_cancel] using
            abs_add_le (partialU D φ p-(-d/u)*(1-Real.sqrt (v u/u))) ((-d/u)*(1-Real.sqrt (v u/u)))
        _ ≤ A*x^(1-α+α/(2*d^2))+x⁻¹ := add_le_add hU h0
        _ ≤ (1+A)*x⁻¹ := by linarith only [mul_le_mul_of_nonneg_left h1 hA]
    let k := K*(d^2+2)*x^(d^2+1)
    have hyEq : y = K*x^(d^2+2) := by
      dsimp only [y,x]
      rw [hv,abs_neg,abs_of_nonneg (by positivity)]
    have hk : k = (d^2+2)*y/x := by
      rw [hyEq,show d^2+2 = (d^2+1)+1 by ring,Real.rpow_add_one hx.ne']
      dsimp only [k]
      field_simp
      ring
    have hk₀ : 0 ≤ k := by dsimp only [k]; positivity
    have hk₁ : k ≤ 3 := by
      rw [hk,mul_div_assoc]
      exact (mul_le_of_le_one_right (by positivity) ((div_le_one hx).mpr hyx)).trans (by linarith)
    have hDen : 0 < y+Real.sqrt (u*v u) := add_pos_of_pos_of_nonneg hy (Real.sqrt_nonneg _)
    have hMain : k*|d/(y+Real.sqrt (u*v u))| ≤ 3*x⁻¹ := by
      rw [abs_div,abs_of_pos hDen]
      have hD₀ := div_le_div_of_nonneg_right hdabs hDen.le
      refine (mul_le_mul_of_nonneg_left hD₀ hk₀).trans ?_
      rw [hk]
      have hSmall : y/(y+Real.sqrt (u*v u)) ≤ 1 :=
        (div_le_one hDen).mpr (le_add_of_nonneg_right (Real.sqrt_nonneg _))
      calc
        (d^2+2)*y/x*(1/(y+Real.sqrt (u*v u))) =
            ((d^2+2)*(y/(y+Real.sqrt (u*v u))))*x⁻¹ := by ring
        _ ≤ 3*x⁻¹ := mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_right (by positivity) hSmall).trans (by linarith)) (inv_nonneg.mpr hx.le)
    have hPow : x^(1-α) ≤ x⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hx hx₁ (by linarith only [hα])
    have hDv : k*|partialV D φ p| ≤ 3*(1+A)*x⁻¹ := by
      have hTri : |partialV D φ p| ≤ |partialV D φ p-d/(y+Real.sqrt (u*v u))| +
          |d/(y+Real.sqrt (u*v u))| := by
        simpa only [sub_add_cancel] using
          abs_add_le (partialV D φ p-d/(y+Real.sqrt (u*v u))) (d/(y+Real.sqrt (u*v u)))
      calc
        _ ≤ k*(A*x^(1-α)+|d/(y+Real.sqrt (u*v u))|) :=
          mul_le_mul_of_nonneg_left (hTri.trans (add_le_add hV le_rfl)) hk₀
        _ = k*(A*x^(1-α))+k*|d/(y+Real.sqrt (u*v u))| := mul_add _ _ _
        _ ≤ 3*(A*x⁻¹)+3*x⁻¹ := add_le_add
          (mul_le_mul hk₁ (mul_le_mul_of_nonneg_left hPow hA) (by positivity) (by norm_num)) hMain
        _ = _ := by ring
    have hDer := Rii283.hasDerivWithinAt_curve_trace (hφ.differentiableOn (by norm_num))
      hMap hu (Rii283.vCurve_hasDerivAt hd hu₀).hasDerivWithinAt
    dsimp only [ψ]
    rw [hDer.derivWithin (uniqueDiffOn_Icc hIn u hu)]
    calc
      _ ≤ |partialU D φ p|+|k*partialV D φ p| := abs_add_le _ _
      _ ≤ (1+A)*x⁻¹+3*(1+A)*x⁻¹ := by rw [abs_mul,abs_of_nonneg hk₀]; exact add_le_add hDu hDv
      _ = _ := by ring

end CriticalCollapse.RrChainD
