module

public import CriticalCollapse.Proofs.ExtOwnerB.RectangleLinear

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph node P5IMP-DA3, Cauchy–Schwarz algebra
(P51-P52-IMPROVE section 4.2): a nonnegative quadratic yields the
product bound, including either zero amplitude. -/
theorem product_bound_of_quadratic {P A B : ℝ} (_hP : 0 ≤ P) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hquad : ∀ t : ℝ, 0 ≤ A^2*t^2-2*P*t+B^2) : P ≤ A*B := by
  by_cases hAz : A = 0
  · subst A
    by_contra hbad
    have hp : 0 < P := by simpa only [zero_mul,not_le] using hbad
    have hh := hquad ((B^2+1)/(2*P))
    have he : 2*P*((B^2+1)/(2*P)) = B^2+1 := by field_simp
    nlinarith
  · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
    have hh := hquad (P/A^2)
    have he : A^2*(P/A^2)^2-2*P*(P/A^2)+B^2 = B^2-P^2/A^2 := by field_simp; ring
    rw [he] at hh
    have hm := mul_nonneg (sq_nonneg A) hh
    have he' : A^2*(B^2-P^2/A^2) = A^2*B^2-P^2 := by field_simp
    rw [he'] at hm
    nlinarith [mul_nonneg hA hB]

/-- Graph node P5IMP-DA3, rectangular Cauchy–Schwarz
(P51-P52-IMPROVE section 4.2): the product of the two bulk L2
amplitudes controls the absolute cross integral on a closed rectangle.
Both degenerate rectangles and vanishing amplitudes are included. -/
theorem rectangle_product_bound {a b V A B : ℝ} {f g : ℝ × ℝ → ℝ}
    (hab : a ≤ b) (hV : 0 ≤ V) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ContinuousOn f (Icc a b ×ˢ Icc 0 V))
    (hg : ContinuousOn g (Icc a b ×ˢ Icc 0 V))
    (hff : (∫ s in a..b, ∫ v in 0..V, (f (s,v))^2) ≤ A^2)
    (hgg : (∫ s in a..b, ∫ v in 0..V, (g (s,v))^2) ≤ B^2) :
    (∫ s in a..b, ∫ v in 0..V, |f (s,v)*g (s,v)|) ≤ A*B := by
  let P := ∫ s in a..b, ∫ v in 0..V, |f (s,v)*g (s,v)|
  have hP : 0 ≤ P := by
    apply intervalIntegral.integral_nonneg_of_forall hab
    intro s
    exact intervalIntegral.integral_nonneg_of_forall hV (fun v => abs_nonneg _)
  apply product_bound_of_quadratic hP hA hB
  intro t
  have hn : 0 ≤ ∫ s in a..b, ∫ v in 0..V, (t*|f (s,v)|-|g (s,v)|)^2 := by
    apply intervalIntegral.integral_nonneg_of_forall hab
    intro s
    exact intervalIntegral.integral_nonneg_of_forall hV (fun v => sq_nonneg _)
  have he : (∫ s in a..b, ∫ v in 0..V, (t*|f (s,v)|-|g (s,v)|)^2) =
      t^2*(∫ s in a..b, ∫ v in 0..V, (f (s,v))^2)-2*t*P+
        (∫ s in a..b, ∫ v in 0..V, (g (s,v))^2) := by
    have heq : (fun p => (t*|f p|-|g p|)^2) =
        fun p => (t^2*(f p)^2+(-2*t)*|f p*g p|)+(g p)^2 := by
      funext p
      rw [abs_mul]
      nlinarith [sq_abs (f p),sq_abs (g p)]
    change (∫ s in a..b, ∫ v in 0..V, (fun p => (t*|f p|-|g p|)^2) (s,v)) = _
    rw [heq,rectangle_integral_add
      (f := fun p => t^2*(f p)^2+(-2*t)*|f p*g p|) (g := fun p => (g p)^2)
      hab hV ((continuousOn_const.mul (hf.pow 2)).add (continuousOn_const.mul (hf.mul hg).abs)) (hg.pow 2),
      rectangle_integral_add (f := fun p => t^2*(f p)^2) (g := fun p => (-2*t)*|f p*g p|)
      hab hV (continuousOn_const.mul (hf.pow 2)) (continuousOn_const.mul (hf.mul hg).abs),
      rectangle_integral_const_mul (t^2) (fun p => (f p)^2),
      rectangle_integral_const_mul (-2*t) (fun p => |f p*g p|)]
    dsimp only [P]
    ring
  rw [he] at hn
  have hh := mul_le_mul_of_nonneg_left hff (sq_nonneg t)
  nlinarith

end CriticalCollapse.ExtOwnerB
