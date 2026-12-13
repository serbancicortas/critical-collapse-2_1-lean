module

public import CriticalCollapse.Proofs.ExtOwnerB.RectangleBounds

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set MeasureTheory

/-- Graph node P5IMP-DA2, integration step (source L2240–2244):
linearity of the double integral on continuous rectangular sources. -/
theorem rectangle_integral_add {a b c d : ℝ} {f g : ℝ × ℝ → ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hf : ContinuousOn f (Icc a b ×ˢ Icc c d))
    (hg : ContinuousOn g (Icc a b ×ˢ Icc c d)) :
    (∫ s in a..b, ∫ t in c..d, f (s,t)+g (s,t)) =
      (∫ s in a..b, ∫ t in c..d, f (s,t))+(∫ s in a..b, ∫ t in c..d, g (s,t)) := by
  have he : (∫ s in a..b, ∫ t in c..d, f (s,t)+g (s,t)) =
      ∫ s in a..b, (∫ t in c..d, f (s,t))+(∫ t in c..d, g (s,t)) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hab] at hs
    exact intervalIntegral.integral_add
      ((hf.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => ⟨hs,ht⟩)).intervalIntegrable_of_Icc hcd)
      ((hg.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => ⟨hs,ht⟩)).intervalIntegrable_of_Icc hcd)
  rw [he]
  exact intervalIntegral.integral_add
    (rectangle_outer_integrable hab hcd hf) (rectangle_outer_integrable hab hcd hg)

/-- Graph node P5IMP-DA2, integration step (source L2240–2244):
a finite sum of commutator terms commutes with the rectangular integral. -/
theorem rectangle_integral_sum {a b c d : ℝ} {ι : Type*} (s : Finset ι)
    (f : ι → ℝ × ℝ → ℝ) (hab : a ≤ b) (hcd : c ≤ d)
    (hf : ∀ j ∈ s, ContinuousOn (f j) (Icc a b ×ˢ Icc c d)) :
    (∫ u in a..b, ∫ V in c..d, ∑ j ∈ s, f j (u,V)) =
      ∑ j ∈ s, ∫ u in a..b, ∫ V in c..d, f j (u,V) := by
  have he : (∫ u in a..b, ∫ V in c..d, ∑ j ∈ s, f j (u,V)) =
      ∫ u in a..b, ∑ j ∈ s, ∫ V in c..d, f j (u,V) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hab] at hu
    apply intervalIntegral.integral_finsetSum
    intro j hj
    exact ((hf j hj).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun V hV => ⟨hu,hV⟩)).intervalIntegrable_of_Icc hcd
  rw [he]
  exact intervalIntegral.integral_finsetSum (fun j hj => rectangle_outer_integrable hab hcd (hf j hj))

/-- Graph node P5IMP-DA2, integration step (source L2240–2244):
constant scalar coefficients pass through both interval integrals. -/
theorem rectangle_integral_const_mul {a b c d : ℝ} (C : ℝ) (f : ℝ × ℝ → ℝ) :
    (∫ u in a..b, ∫ V in c..d, C*f (u,V)) = C*(∫ u in a..b, ∫ V in c..d, f (u,V)) := by
  simp only [intervalIntegral.integral_const_mul]

/-- Graph node P5IMP-DA2, summation step (source L2240–2244):
binomial scalar cross terms and the potential term are bounded after
rectangular integration, with their exact total binomial coefficient. -/
theorem rectangle_convolution_bound {a b c d Λ A B C : ℝ} (i : ℕ)
    (X O : ℝ × ℝ → ℝ) (f g : ℕ → ℝ × ℝ → ℝ)
    (hab : a ≤ b) (hcd : c ≤ d)
    (_hX : ContinuousOn X (Icc a b ×ˢ Icc c d))
    (hO : ContinuousOn O (Icc a b ×ˢ Icc c d))
    (hf : ∀ j ≤ i, ContinuousOn (f j) (Icc a b ×ˢ Icc c d))
    (hg : ∀ j ≤ i, ContinuousOn (g j) (Icc a b ×ˢ Icc c d))
    (heq : ∀ p ∈ Icc a b ×ˢ Icc c d,
      X p = -(∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*(f j p+g j p))+(Λ/2)*O p)
    (hF : ∀ j ≤ i, |∫ s in a..b, ∫ t in c..d, f j (s,t)| ≤ A)
    (hG : ∀ j ≤ i, |∫ s in a..b, ∫ t in c..d, g j (s,t)| ≤ B)
    (hPot : |∫ s in a..b, ∫ t in c..d, O (s,t)| ≤ C) :
    |∫ s in a..b, ∫ t in c..d, X (s,t)| ≤ (2:ℝ)^i*(A+B)+(|Λ|/2)*C := by
  let S := fun p => ∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*(f j p+g j p)
  have hS : ContinuousOn S (Icc a b ×ˢ Icc c d) :=
    continuousOn_finsetSum _ (fun j hj =>
      continuousOn_const.mul ((hf j (by simpa using hj)).add (hg j (by simpa using hj))))
  have hsum : (∫ s in a..b, ∫ t in c..d, S (s,t)) =
      ∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*
        ((∫ s in a..b, ∫ t in c..d, f j (s,t))+(∫ s in a..b, ∫ t in c..d, g j (s,t))) := by
    dsimp only [S]
    rw [rectangle_integral_sum (Finset.range (i+1)) (fun j p => (i.choose j:ℝ)*(f j p+g j p)) hab hcd
      (fun j hj => continuousOn_const.mul ((hf j (by simpa using hj)).add (hg j (by simpa using hj))))]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ i := by simpa using hj
    rw [rectangle_integral_const_mul (i.choose j:ℝ) (fun p => f j p+g j p),
      rectangle_integral_add (f := f j) (g := g j) hab hcd (hf j hj') (hg j hj')]
  have hint : (∫ s in a..b, ∫ t in c..d, X (s,t)) =
      -(∫ s in a..b, ∫ t in c..d, S (s,t))+(Λ/2)*(∫ s in a..b, ∫ t in c..d, O (s,t)) := by
    have he : (∫ s in a..b, ∫ t in c..d, X (s,t)) =
        ∫ s in a..b, ∫ t in c..d, -S (s,t)+(Λ/2)*O (s,t) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hab] at hs
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hcd] at ht
      exact heq (s,t) ⟨hs,ht⟩
    rw [he,rectangle_integral_add (f := fun p => -S p) (g := fun p => (Λ/2)*O p)
      hab hcd hS.neg (continuousOn_const.mul hO),rectangle_integral_const_mul]
    simp only [intervalIntegral.integral_neg]
  rw [hint,hsum]
  apply (abs_add_le _ _).trans
  rw [abs_neg,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply add_le_add _ (mul_le_mul_of_nonneg_left hPot (by positivity))
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*(A+B) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans (add_le_add (hF j (by simpa using hj)) (hG j (by simpa using hj))))
        (Nat.cast_nonneg _)
    _ = _ := by
      rw [← Finset.sum_mul]
      have hh : (∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)) = (2:ℝ)^i := by
        exact_mod_cast Nat.sum_range_choose i
      rw [hh]

end CriticalCollapse.ExtOwnerB
