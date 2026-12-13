module

public import CriticalCollapse.Proofs.LocexLean.JetAlgebra

@[expose] public section

namespace CriticalCollapse.LocexLean

open Finset

/-- Graph node LOCEX-JET: balanced binomial
coefficients are the exact four-index multinomial coefficient. -/
theorem locexJet_multinomial_four (a b c d : ℕ) :
    (({a,b} : Multiset ℕ)+{c,d}).multinomial =
      (a+b+c+d).choose (c+d)*(a+b).choose b*(c+d).choose d := by
  have hpair (x y : ℕ) : ({x,y} : Multiset ℕ).multinomial = (x+y).choose x := by
    simp [Multiset.multinomial_cons]
  have hsum (x y : ℕ) : ({x,y} : Multiset ℕ).sum = x+y := by
    change (x ::ₘ y ::ₘ 0).sum = x+y
    simp
  rw [Multiset.multinomial_add,hpair,hpair,Multiset.sum_add,hsum,hsum]
  have hab : (a+b).choose a = (a+b).choose b := Nat.choose_symm_of_eq_add (by omega)
  have hcd : (c+d).choose c = (c+d).choose d := Nat.choose_symm_of_eq_add (by omega)
  have hall : (a+b+c+d).choose (a+b) = (a+b+c+d).choose (c+d) :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [show (a+b)+(c+d) = a+b+c+d by omega,hall,hab,hcd]

/-- Graph node LOCEX-JET: the explicit coefficient
in a balanced four-factor derivative expansion equals its source multinomial. -/
theorem locexJet_multinomial_four_indices {n i j k : ℕ} (hi : i ≤ n)
    (hj : j ≤ n-i) (hk : k ≤ i) :
    (({n-i-j,j} : Multiset ℕ)+{i-k,k}).multinomial = n.choose i*(n-i).choose j*i.choose k := by
  rw [locexJet_multinomial_four]
  have h1 : n-i-j+j = n-i := by omega
  have h2 : i-k+k = i := by omega
  have h3 : n-i-j+j+(i-k)+k = n := by omega
  rw [h1,h2,show n-i+(i-k)+k = n by omega]

/-- Graph node LOCEX-JET (arXiv v1 L.913): full
four-factor jetProduct expansion with genuine multinomial coefficients.
The indices (n-i-j,j,i-k,k) enumerate exactly the nonnegative four-tuples of sum n. -/
theorem locexJet_product_four_multinomial (f g h q : ℕ → ℝ) (n : ℕ) :
    jetProduct (jetProduct f g) (jetProduct h q) n =
      ∑ i ∈ range (n+1), ∑ j ∈ range (n-i+1), ∑ k ∈ range (i+1),
        ((({n-i-j,j} : Multiset ℕ)+{i-k,k}).multinomial : ℝ)*
          (f (n-i-j)*g j*h (i-k)*q k) := by
  unfold jetProduct
  simp only [mul_sum,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro k hk
  rw [locexJet_multinomial_four_indices (by have := mem_range.mp hi; omega)
    (by have := mem_range.mp hj; omega) (by have := mem_range.mp hk; omega)]
  push_cast
  ring


/-- Graph node LOCEX-JET: balanced cubic
binomial coefficients are exactly the three-index multinomial coefficient. -/
theorem locexJet_multinomial_three (a b c : ℕ) :
    (({a,b} : Multiset ℕ)+{c}).multinomial = (a+b+c).choose c*(a+b).choose b := by
  have hpair : ({a,b} : Multiset ℕ).multinomial = (a+b).choose a := by
    simp [Multiset.multinomial_cons]
  have hsum : ({a,b} : Multiset ℕ).sum = a+b := by
    change (a ::ₘ b ::ₘ 0).sum = a+b
    simp
  rw [Multiset.multinomial_add,hpair,Multiset.multinomial_singleton,
    Multiset.sum_add,hsum,Multiset.sum_singleton,mul_one]
  rw [Nat.choose_symm_of_eq_add (show a+b+c = c+(a+b) by omega),
    Nat.choose_symm_of_eq_add (show a+b = b+a by omega)]

/-- Graph node LOCEX-JET: explicit cubic
coefficient in the iterated-binomial parametrization of the source sum. -/
theorem locexJet_multinomial_three_indices {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n-i) :
    (({n-i-j,j} : Multiset ℕ)+{i}).multinomial = n.choose i*(n-i).choose j := by
  rw [locexJet_multinomial_three]
  have h1 : n-i-j+j = n-i := by omega
  rw [h1,show n-i+i = n by omega]

/-- Graph node LOCEX-JET (arXiv v1 L.914): full
three-factor derivative sum with genuine source multinomial coefficients. -/
theorem locexJet_product_three_multinomial (f g h : ℕ → ℝ) (n : ℕ) :
    jetProduct (jetProduct f g) h n =
      ∑ i ∈ range (n+1), ∑ j ∈ range (n-i+1),
        ((({n-i-j,j} : Multiset ℕ)+{i}).multinomial : ℝ)*(f (n-i-j)*g j*h i) := by
  unfold jetProduct
  simp only [mul_sum,sum_mul]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [locexJet_multinomial_three_indices (by have := mem_range.mp hi; omega)
    (by have := mem_range.mp hj; omega)]
  push_cast
  ring

end CriticalCollapse.LocexLean
