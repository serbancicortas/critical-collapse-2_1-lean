module

public import CriticalCollapse.Proofs.Pa236.Weights

/- Reused from the partial analytic development, with source references and
within-domain conventions retained. -/

@[expose] public section
namespace CriticalCollapse.Ext244

/-- P52G-FB (P52-GAPS L90–99): multiplication of two source
weights, followed by absorption of the excess exponent on 0 < x ≤ 1. -/
theorem p52gFb_weight_product {x A B E : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hE : E ≤ A+B) :
    x^A*x^B ≤ x^E := by
  rw [← Real.rpow_add hx]
  exact Real.rpow_le_rpow_of_exponent_ge hx hx1 hE

/-- P52G-FB (P52-GAPS L94–98): each normal log-radius
difference in the residual has exactly the desired forcing weight. -/
theorem p52gFb_normal_term {x V w δ C d : ℝ} {i l : ℕ}
    (hx : 0 < x) (hl : l ≤ i)
    (hd : |d| ≤ C*V*x^(((l:ℝ)+1)*w+δ)) :
    x^(((i-l:ℕ):ℝ)*w-1)*|d| ≤
      C*V*x^(((i:ℝ)+1)*w+δ-1) := by
  have he : ((i-l:ℕ):ℝ) = (i:ℝ)-(l:ℝ) := Nat.cast_sub hl
  calc
    x^(((i-l:ℕ):ℝ)*w-1)*|d| ≤
        x^(((i-l:ℕ):ℝ)*w-1)*(C*V*x^(((l:ℝ)+1)*w+δ)) :=
      mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg hx.le _)
    _ = C*V*(x^(((i-l:ℕ):ℝ)*w-1)*x^(((l:ℝ)+1)*w+δ)) := by ring
    _ = _ := by rw [← Real.rpow_add hx,he]; congr 2; ring

/-- P52G-FB (P52-GAPS L94–98): the mixed log-radius
difference gives the same forcing weight, including l = 0. -/
theorem p52gFb_mixed_term {x V w δ C d : ℝ} {i l : ℕ}
    (hx : 0 < x) (hl : l ≤ i)
    (hd : |d| ≤ C*V*x^((l:ℝ)*w-1+δ)) :
    x^((((i+1-l:ℕ):ℝ))*w)*|d| ≤
      C*V*x^(((i:ℝ)+1)*w+δ-1) := by
  have he : ((i+1-l:ℕ):ℝ) = (i:ℝ)+1-(l:ℝ) := by
    rw [Nat.cast_sub (by omega : l ≤ i+1),Nat.cast_add,Nat.cast_one]
  calc
    x^((((i+1-l:ℕ):ℝ))*w)*|d| ≤
        x^((((i+1-l:ℕ):ℝ))*w)*(C*V*x^((l:ℝ)*w-1+δ)) :=
      mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg hx.le _)
    _ = C*V*(x^((((i+1-l:ℕ):ℝ))*w)*x^((l:ℝ)*w-1+δ)) := by ring
    _ = _ := by rw [← Real.rpow_add hx,he]; congr 2; ring

/-- P52G-FB (P52-GAPS L90–99, using the final three-term
renormalized-phi bound at source L2014–2015): the complete finite-sum
and weight argument. The two inputs are precisely LR2 and that residual
bound, with their coefficients displayed. The output coefficient is fixed
before x, V, delta, the jets, and the forcing value. -/
theorem p52gFb_three_term_bound
    (k : ℕ) (C_L C_R : ℝ) (hCL : 0 ≤ C_L) (hCR : 0 < C_R) :
    ∃ C_FB : ℝ, 0 < C_FB ∧
      ∀ (x V w δ F : ℝ) (D E : ℕ → ℝ),
      0 < x → x ≤ 1 → 0 ≤ V → δ ≤ w →
      ∀ i : ℕ, i < k →
      (∀ l ≤ i, |D l| ≤ C_L*V*x^(((l:ℝ)+1)*w+δ)) →
      (∀ l ≤ i, |E l| ≤ C_L*V*x^((l:ℝ)*w-1+δ)) →
      |F| ≤ C_R * (V*x^(((i:ℝ)+2)*w-1) +
        (∑ l ∈ Finset.range (i+1), x^(((i-l:ℕ):ℝ)*w-1)*|D l|) +
        ∑ l ∈ Finset.range (i+1), x^(((i+1-l:ℕ):ℝ)*w)*|E l|) →
      |F| ≤ C_FB*V*x^(((i:ℝ)+1)*w+δ-1) := by
  refine ⟨C_R*(1+2*(k:ℝ)*C_L),mul_pos hCR (by positivity),?_⟩
  intro x V w δ F D E hx hx1 hV hδ i hi hD hE hF
  let W := V*x^(((i:ℝ)+1)*w+δ-1)
  have hW : 0 ≤ W := mul_nonneg hV (Real.rpow_nonneg hx.le _)
  have hbase : V*x^(((i:ℝ)+2)*w-1) ≤ W := by
    apply mul_le_mul_of_nonneg_left _ hV
    exact Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)
  have hsumD : (∑ l ∈ Finset.range (i+1), x^(((i-l:ℕ):ℝ)*w-1)*|D l|) ≤
      (k:ℝ)*C_L*W := by
    calc
      _ ≤ ∑ _l ∈ Finset.range (i+1), C_L*W := by
        apply Finset.sum_le_sum
        intro l hl
        simpa only [W, mul_assoc] using p52gFb_normal_term hx (by simpa using Finset.mem_range.mp hl)
          (hD l (by simpa using Finset.mem_range.mp hl))
      _ = ((i+1:ℕ):ℝ)*C_L*W := by simp [mul_assoc]
      _ ≤ (k:ℝ)*C_L*W := by
        gcongr
        exact_mod_cast hi
  have hsumE : (∑ l ∈ Finset.range (i+1), x^(((i+1-l:ℕ):ℝ)*w)*|E l|) ≤
      (k:ℝ)*C_L*W := by
    calc
      _ ≤ ∑ _l ∈ Finset.range (i+1), C_L*W := by
        apply Finset.sum_le_sum
        intro l hl
        simpa only [W, mul_assoc] using p52gFb_mixed_term hx (by simpa using Finset.mem_range.mp hl)
          (hE l (by simpa using Finset.mem_range.mp hl))
      _ = ((i+1:ℕ):ℝ)*C_L*W := by simp [mul_assoc]
      _ ≤ (k:ℝ)*C_L*W := by
        gcongr
        exact_mod_cast hi
  calc
    |F| ≤ C_R*(W+(k:ℝ)*C_L*W+(k:ℝ)*C_L*W) :=
      hF.trans (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add hbase hsumD) hsumE) hCR.le)
    _ = _ := by dsimp [W]; ring

end CriticalCollapse.Ext244
