module

public import CriticalCollapse.Proofs.Mgi284.Algebra

@[expose] public section
namespace CriticalCollapse.Mgi284

/-- Graph node `MG-H2#coeff-kappa`: the four
explicit integrated source error bounds sum to at most 42 W r*² E².
The e₁ bound combines its X and derivative-of-psi contributions. -/
theorem mgH2_kappa_sum {ρ rs W E e1 e2 e3 e4 : ℝ}
    (hρ : 0 ≤ ρ) (hrs : 0 ≤ rs) (hrs1 : rs ≤ 1) (hW : 0 ≤ W)
    (he1 : |e1| ≤ (35 / 2 : ℝ) * rs ^ (1 + ρ) * (W * rs) * E ^ 2)
    (he2 : |e2| ≤ 2 * rs * (W * rs) * E ^ 2)
    (he3 : |e3| ≤ Real.sqrt 2 * rs * (W * rs) * E ^ 2)
    (he4 : |e4| ≤ 21 * rs ^ (1 + ρ) * (W * rs) * E ^ 2) :
    |e1| + |e2| + |e3| + |e4| ≤ 42 * W * rs ^ 2 * E ^ 2 := by
  have hp : rs ^ (1 + ρ) ≤ rs := by
    calc _ = rs ^ (ρ + 1) := by rw [add_comm]
         _ = rs ^ ρ * rs := Real.rpow_add_one' hrs (by linarith)
         _ ≤ 1 * rs := mul_le_mul_of_nonneg_right (Real.rpow_le_one hrs hrs1 hρ) hrs
         _ = rs := one_mul _
  have hs : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  have hn : 0 ≤ (W * rs) * E ^ 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_right hp hn
  have h2 := mul_le_mul_of_nonneg_right hs (mul_nonneg hrs hn)
  nlinarith only [he1,he2,he3,he4,h1,h2]

/-- Graph node `MG-H2#coeff-kappa`: the inherited
r*≤10⁻³ and S2 consequence W r*≤1/2000 give the exact absorption coefficient
2.1·10⁻⁵, without an assumption on the size of the finite energy. -/
theorem mgH2_kappa_small {rs W E : ℝ} (hrs : 0 ≤ rs) (hrs1 : rs ≤ 1 / 1000)
    (_hW : 0 ≤ W) (hS2 : W * rs ≤ 1 / 2000) :
    42 * W * rs ^ 2 * E ^ 2 ≤ (21 / 1000000 : ℝ) * E ^ 2 := by
  have hprod := mul_le_mul hS2 hrs1 hrs (by norm_num : (0 : ℝ) ≤ 1 / 2000)
  have hh := mul_le_mul_of_nonneg_right hprod (sq_nonneg E)
  nlinarith only [hh]

end CriticalCollapse.Mgi284
