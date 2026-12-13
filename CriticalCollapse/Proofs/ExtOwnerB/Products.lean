module

public import CriticalCollapse.Proofs.Cm232.Calculus
public import CriticalCollapse.Proofs.Pa236.LapseJets

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph nodes P52G-TL/TR, analytic intermediate (P52-GAPS L110–134):
the classical within-domain Leibniz formula adds the two real weights. -/
theorem normal_product_bound {I J : Set ℝ} {n : ℕ}
    {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {x w a b A B : ℝ}
    (hJ : J.OrdConnected) (hJn : J.Nontrivial)
    (hD : UniqueDiffOn ℝ (I ×ˢ J))
    (hf : ContDiffOn ℝ n f (I ×ˢ J)) (hg : ContDiffOn ℝ n g (I ×ˢ J))
    (hp : p ∈ I ×ˢ J) (hx : 0 < x)
    (hfb : ∀ j ≤ n, |((partialV (I ×ˢ J))^[j] f) p| ≤ A*x^((j:ℝ)*w+a))
    (hgb : ∀ j ≤ n, |((partialV (I ×ˢ J))^[j] g) p| ≤ B*x^((j:ℝ)*w+b)) :
    |((partialV (I ×ˢ J))^[n] (fun q => f q*g q)) p| ≤
      (2:ℝ)^n*A*B*x^((n:ℝ)*w+a+b) := by
  rw [Bnc04b.auxiliaryNormal_product hJ hJn hD hf hg hp]
  unfold Bnc04b.auxiliaryJetProduct
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1),
        |(n.choose j:ℝ)*((partialV (I ×ˢ J))^[j] f) p *
          ((partialV (I ×ˢ J))^[n-j] g) p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (n+1),
        (n.choose j:ℝ)*(A*B*x^((n:ℝ)*w+a+b)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      calc
        _ ≤ (n.choose j:ℝ)*(A*x^((j:ℝ)*w+a))*(B*x^(((n-j:ℕ):ℝ)*w+b)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hfb j hjn) (Nat.cast_nonneg _))
            (hgb (n-j) (Nat.sub_le _ _)) (abs_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (hfb j hjn)))
        _ = _ := by
          rw [Nat.cast_sub hjn]
          calc
            _ = (n.choose j:ℝ)*(A*B*(x^((j:ℝ)*w+a)*
              x^(((n:ℝ)-(j:ℝ))*w+b))) := by ring
            _ = _ := by
              rw [← Real.rpow_add hx]
              congr 3
              ring
    _ = _ := by
      rw [← Finset.sum_mul]
      have hc : (∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)) = (2:ℝ)^n := by
        exact_mod_cast Nat.sum_range_choose n
      rw [hc]
      ring

/-- Graph nodes P52G-TL/TR, analytic intermediate (P52-GAPS L112–134):
shifting a frozen V-jet shifts its real outgoing weight by w. -/
theorem shifted_weight {x w a C : ℝ} {n : ℕ} {f : ℝ × ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (h : |((partialV D)^[n+1] f) p| ≤ C*x^(((n:ℝ)+1)*w+a)) :
    |((partialV D)^[n] (partialV D f)) p| ≤ C*x^((n:ℝ)*w+(w+a)) := by
  simpa only [Function.iterate_succ_apply,show (n:ℝ)*w+(w+a) =
    ((n:ℝ)+1)*w+a by ring] using h

end CriticalCollapse.ExtOwnerB
