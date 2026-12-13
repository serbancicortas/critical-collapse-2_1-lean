module

public import CriticalCollapse.Proofs.Ext244.Estimates

/- Reused from the partial analytic development, with source references and
within-domain conventions retained. -/

@[expose] public section
namespace CriticalCollapse.Ext244

/-- P52G-LR, an intermediate for P52G-FB (P52-GAPS L87–88):
a binary monomial preserves the outgoing jet scale t^n. -/
theorem p52gLr_nat_product {n j : ℕ} (hj : j ≤ n) {a b A B t : ℝ}
    (hA : 0 ≤ A) (_hB : 0 ≤ B) (ht : 0 ≤ t)
    (ha : |a| ≤ A*t^j) (hb : |b| ≤ B*t^(n-j)) :
    |a*b| ≤ A*B*t^n := by
  rw [abs_mul]
  calc
    _ ≤ (A*t^j)*(B*t^(n-j)) := mul_le_mul ha hb (abs_nonneg _) (by positivity)
    _ = A*B*(t^j*t^(n-j)) := by ring
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le hj]

/-- P52G-LR, an intermediate for P52G-FB (P52-GAPS L87–88):
the source Leibniz convolution preserves weighted bounds and relative
differences. It applies to the pure log-radius and mixed log-radius
expansions, with scales (x*t,x⁻¹) and (1,x⁻¹), respectively. -/
theorem p52gLr_convolution {n : ℕ} {A B S R t ρ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hS : 0 ≤ S) (hR : 0 ≤ R) (ht : 0 ≤ t) (hρ : 0 ≤ ρ)
    (f g F G : ℕ → ℝ)
    (hf : ∀ j ≤ n, |f j| ≤ A*S*t^j) (hg : ∀ j ≤ n, |g j| ≤ B*R*t^j)
    (hF : ∀ j ≤ n, |F j| ≤ A*S*t^j) (hG : ∀ j ≤ n, |G j| ≤ B*R*t^j)
    (hdf : ∀ j ≤ n, |f j-F j| ≤ A*ρ*S*t^j)
    (hdg : ∀ j ≤ n, |g j-G j| ≤ B*ρ*R*t^j) :
    |∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*f j*g (n-j)| ≤
        (2:ℝ)^n*A*B*S*R*t^n ∧
    |∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*F j*G (n-j)| ≤
        (2:ℝ)^n*A*B*S*R*t^n ∧
    |(∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*f j*g (n-j))-
      (∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*F j*G (n-j))| ≤
        (2:ℝ)^(n+1)*A*B*ρ*S*R*t^n := by
  have hsum : (∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)) = (2:ℝ)^n := by
    exact_mod_cast Nat.sum_range_choose n
  have hbound (f g : ℕ → ℝ)
      (hf : ∀ j ≤ n, |f j| ≤ A*S*t^j) (hg : ∀ j ≤ n, |g j| ≤ B*R*t^j) :
      |∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*f j*g (n-j)| ≤
        (2:ℝ)^n*A*B*S*R*t^n := by
    calc
      _ ≤ ∑ j ∈ Finset.range (n+1), |(n.choose j:ℝ)*f j*g (n-j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*(A*B*S*R*t^n) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjn : j ≤ n := by simpa using Finset.mem_range.mp hj
        have hp := p52gLr_nat_product hjn (mul_nonneg hA hS) (mul_nonneg hB hR) ht
          (hf j hjn) (hg (n-j) (Nat.sub_le _ _))
        rw [show (n.choose j:ℝ)*f j*g (n-j) = (n.choose j:ℝ)*(f j*g (n-j)) by ring,
          abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
        convert mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (n.choose j)) using 1; ring
      _ = _ := by rw [← Finset.sum_mul,hsum]; ring
  refine ⟨hbound f g hf hg,hbound F G hF hG,?_⟩
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1),
        |(n.choose j:ℝ)*f j*g (n-j)-(n.choose j:ℝ)*F j*G (n-j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*(2*A*B*ρ*S*R*t^n) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjn : j ≤ n := by simpa using Finset.mem_range.mp hj
      have he : (n.choose j:ℝ)*f j*g (n-j)-(n.choose j:ℝ)*F j*G (n-j) =
          (n.choose j:ℝ)*((f j-F j)*g (n-j)+F j*(g (n-j)-G (n-j))) := by ring
      rw [he,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have h1 := p52gLr_nat_product hjn (by positivity : 0 ≤ A*ρ*S)
        (mul_nonneg hB hR) ht (hdf j hjn) (hg (n-j) (Nat.sub_le _ _))
      have h2 := p52gLr_nat_product hjn (mul_nonneg hA hS)
        (by positivity : 0 ≤ B*ρ*R) ht (hF j hjn) (hdg (n-j) (Nat.sub_le _ _))
      exact (abs_add_le _ _).trans (by nlinarith [h1,h2])
    _ = _ := by rw [← Finset.sum_mul,hsum,pow_succ]; ring

end CriticalCollapse.Ext244
