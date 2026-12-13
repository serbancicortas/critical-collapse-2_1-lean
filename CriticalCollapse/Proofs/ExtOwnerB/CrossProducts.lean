module

public import CriticalCollapse.Proofs.ExtOwnerB.ProductDifferences

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph node P5IMP-DA1, product step (P51-P52-IMPROVE L216–225):
commuted products of two different solutions, at the same point, retain
the epsilon amplitude and the extra difference weight. -/
theorem normal_cross_product_bound {I J : Set ℝ} {n : ℕ}
    {f g f₀ g₀ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {x V w a b d A B C E : ℝ}
    (hJ : J.OrdConnected) (hJn : J.Nontrivial)
    (hD : UniqueDiffOn ℝ (I ×ˢ J))
    (hf : ContDiffOn ℝ n f (I ×ˢ J)) (hg : ContDiffOn ℝ n g (I ×ˢ J))
    (hf₀ : ContDiffOn ℝ n f₀ (I ×ˢ J)) (hg₀ : ContDiffOn ℝ n g₀ (I ×ˢ J))
    (hp : p ∈ I ×ˢ J) (hx : 0 < x)
    (hfb : ∀ j ≤ n, |((partialV (I ×ˢ J))^[j] f) p| ≤ A*x^((j:ℝ)*w+a))
    (hgb : ∀ j ≤ n, |((partialV (I ×ˢ J))^[j] g₀) p| ≤ B*x^((j:ℝ)*w+b))
    (hdf : ∀ j ≤ n,
      |((partialV (I ×ˢ J))^[j] f) p-((partialV (I ×ˢ J))^[j] f₀) p| ≤
        C*V*x^((j:ℝ)*w+a+d))
    (hdg : ∀ j ≤ n,
      |((partialV (I ×ˢ J))^[j] g) p-((partialV (I ×ˢ J))^[j] g₀) p| ≤
        E*V*x^((j:ℝ)*w+b+d)) :
    |((partialV (I ×ˢ J))^[n] (fun z => f z*g z)) p-
      ((partialV (I ×ˢ J))^[n] (fun z => f₀ z*g₀ z)) p| ≤
        (2:ℝ)^n*(A*E+B*C)*V*x^((n:ℝ)*w+a+b+d) := by
  rw [Bnc04b.auxiliaryNormal_product hJ hJn hD hf hg hp,
    Bnc04b.auxiliaryNormal_product hJ hJn hD hf₀ hg₀ hp]
  unfold Bnc04b.auxiliaryJetProduct
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1),
        |(n.choose j:ℝ)*((partialV (I ×ˢ J))^[j] f) p*
          ((partialV (I ×ˢ J))^[n-j] g) p-
          (n.choose j:ℝ)*((partialV (I ×ˢ J))^[j] f₀) p*
          ((partialV (I ×ˢ J))^[n-j] g₀) p| := Finset.abs_sum_le_sum_abs _ _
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
          (n.choose j:ℝ)*((partialV (I ×ˢ J))^[j] f₀) p*
          ((partialV (I ×ˢ J))^[n-j] g₀) p =
          (n.choose j:ℝ)*(((partialV (I ×ˢ J))^[j] f) p*
          ((partialV (I ×ˢ J))^[n-j] g) p-
          ((partialV (I ×ˢ J))^[j] f₀) p*((partialV (I ×ˢ J))^[n-j] g₀) p) by ring,
        abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
    _ = _ := by
      rw [← Finset.sum_mul]
      have hc : (∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)) = (2:ℝ)^n := by
        exact_mod_cast Nat.sum_range_choose n
      rw [hc]; ring


end CriticalCollapse.ExtOwnerB
