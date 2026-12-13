module

public import CriticalCollapse.Proofs.ExtOwnerB.Products

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph nodes P5IMP-W and P5IMP-DA1, product step
(P51-P52-IMPROVE L160–166, L216–225): a product difference gains the
same extra weight as either factor difference. -/
theorem weighted_mul_difference {x V a b d A B C E f₁ f₀ g₁ g₀ : ℝ}
    (hx : 0 < x)
    (hf : |f₁| ≤ A*x^a) (hg : |g₀| ≤ B*x^b)
    (hdf : |f₁-f₀| ≤ C*V*x^(a+d))
    (hdg : |g₁-g₀| ≤ E*V*x^(b+d)) :
    |f₁*g₁-f₀*g₀| ≤ (A*E+B*C)*V*x^(a+b+d) := by
  have hA : 0 ≤ A := by
    have := (abs_nonneg _).trans hf
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos hx _)
  have hB : 0 ≤ B := by
    have := (abs_nonneg _).trans hg
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos hx _)
  have h₁ := mul_le_mul hf hdg (abs_nonneg _) (by positivity : 0 ≤ A*x^a)
  have h₂ := mul_le_mul hg hdf (abs_nonneg _) (by positivity : 0 ≤ B*x^b)
  rw [← abs_mul] at h₁ h₂
  calc
    |f₁*g₁-f₀*g₀| = |f₁*(g₁-g₀)+g₀*(f₁-f₀)| := by congr 1; ring
    _ ≤ |f₁*(g₁-g₀)|+|g₀*(f₁-f₀)| := abs_add_le _ _
    _ ≤ A*x^a*(E*V*x^(b+d))+B*x^b*(C*V*x^(a+d)) := add_le_add h₁ h₂
    _ = _ := by
      calc
        _ = A*E*V*(x^a*x^(b+d))+B*C*V*(x^b*x^(a+d)) := by ring
        _ = _ := by rw [← Real.rpow_add hx,← Real.rpow_add hx]
                    rw [show b+(a+d)=a+(b+d) by ring]
                    rw [show a+(b+d)=a+b+d by ring]
                    ring

/-- Graph nodes P5IMP-W and P5IMP-DA1, commuted product step
(P51-P52-IMPROVE L160–166, L216–225): the full within-domain
Leibniz sum preserves a factor V and its extra outgoing power. -/
theorem normal_product_difference_bound {I J : Set ℝ} {n : ℕ}
    {f g : ℝ × ℝ → ℝ} {p q : ℝ × ℝ} {x V w a b d A B C E : ℝ}
    (hJ : J.OrdConnected) (hJn : J.Nontrivial)
    (hD : UniqueDiffOn ℝ (I ×ˢ J))
    (hf : ContDiffOn ℝ n f (I ×ˢ J)) (hg : ContDiffOn ℝ n g (I ×ˢ J))
    (hp : p ∈ I ×ˢ J) (hq : q ∈ I ×ˢ J) (hx : 0 < x)
    (hfb : ∀ j ≤ n, |((partialV (I ×ˢ J))^[j] f) p| ≤ A*x^((j:ℝ)*w+a))
    (hgb : ∀ j ≤ n, |((partialV (I ×ˢ J))^[j] g) q| ≤ B*x^((j:ℝ)*w+b))
    (hdf : ∀ j ≤ n,
      |((partialV (I ×ˢ J))^[j] f) p-((partialV (I ×ˢ J))^[j] f) q| ≤
        C*V*x^((j:ℝ)*w+a+d))
    (hdg : ∀ j ≤ n,
      |((partialV (I ×ˢ J))^[j] g) p-((partialV (I ×ˢ J))^[j] g) q| ≤
        E*V*x^((j:ℝ)*w+b+d)) :
    |((partialV (I ×ˢ J))^[n] (fun z => f z*g z)) p-
      ((partialV (I ×ˢ J))^[n] (fun z => f z*g z)) q| ≤
        (2:ℝ)^n*(A*E+B*C)*V*x^((n:ℝ)*w+a+b+d) := by
  rw [Bnc04b.auxiliaryNormal_product hJ hJn hD hf hg hp,
    Bnc04b.auxiliaryNormal_product hJ hJn hD hf hg hq]
  unfold Bnc04b.auxiliaryJetProduct
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1),
        |(n.choose j:ℝ)*((partialV (I ×ˢ J))^[j] f) p*
          ((partialV (I ×ˢ J))^[n-j] g) p-
          (n.choose j:ℝ)*((partialV (I ×ˢ J))^[j] f) q*
          ((partialV (I ×ˢ J))^[n-j] g) q| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (n+1),
        (n.choose j:ℝ)*((A*E+B*C)*V*x^((n:ℝ)*w+a+b+d)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hh := weighted_mul_difference hx (hfb j hjn) (hgb (n-j) (Nat.sub_le _ _))
        (hdf j hjn) (hdg (n-j) (Nat.sub_le _ _))
      have he : (j:ℝ)*w+a+(((n-j:ℕ):ℝ)*w+b)+d = (n:ℝ)*w+a+b+d := by
        rw [Nat.cast_sub hjn]; ring
      rw [he] at hh
      rw [show (n.choose j:ℝ)*((partialV (I ×ˢ J))^[j] f) p*
          ((partialV (I ×ˢ J))^[n-j] g) p-
          (n.choose j:ℝ)*((partialV (I ×ˢ J))^[j] f) q*
          ((partialV (I ×ˢ J))^[n-j] g) q =
          (n.choose j:ℝ)*(((partialV (I ×ˢ J))^[j] f) p*
          ((partialV (I ×ˢ J))^[n-j] g) p-
          ((partialV (I ×ˢ J))^[j] f) q*((partialV (I ×ˢ J))^[n-j] g) q) by ring,
        abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
    _ = _ := by
      rw [← Finset.sum_mul]
      have hc : (∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)) = (2:ℝ)^n := by
        exact_mod_cast Nat.sum_range_choose n
      rw [hc]; ring

end CriticalCollapse.ExtOwnerB
