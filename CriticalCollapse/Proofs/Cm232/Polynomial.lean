module

public import CriticalCollapse.Proofs.Cm232.Expansion

@[expose] public section
namespace CriticalCollapse.Cm232
open Set

/-- Graph node P:renormalized-phi-lemma#commuted-equation-identity
(main-2026-12-04.tex L2026–2031): finite algebra giving exactly the
printed inhomogeneity, in the printed order, from the background
commuted equations. W j is the Taylor weight V^j/j!. -/
theorem residual_sum_expansion {k i : ℕ} (hi : i+1 ≤ k)
    (P Q A B a b W : ℕ → ℝ)
    (hbg : ∀ n < k, 2 * Q (n+1) +
      ∑ l ∈ Finset.range (n+1), (n.choose l : ℝ) *
        (Q (n-l) * B (l+1) + P (n+1-l) * A l) = 0) :
    -2 * (∑ j ∈ Finset.range (k-i), Q (i+1+j) * W j) -
      (∑ l ∈ Finset.range (i+1), (i.choose l : ℝ) *
        (a l * (∑ j ∈ Finset.range (k-(i-l+1)+1), P (i-l+1+j) * W j) +
          b (l+1) * (∑ j ∈ Finset.range (k-(i-l)+1), Q (i-l+j) * W j))) =
      (∑ j ∈ Finset.range (k-i), ∑ l ∈ Finset.range (i+1),
        ((i+j).choose l : ℝ) * W j * Q (i+j-l) * (B (l+1)-b (l+1))) +
      (∑ j ∈ Finset.range (k-i), ∑ l ∈ Finset.range (i+1),
        ((i+j).choose l : ℝ) * W j * P (i+j+1-l) * (A l-a l)) +
      (∑ j ∈ Finset.Icc 1 (k-i-1), ∑ l ∈ Finset.Icc (i+1) (i+j),
        ((i+j).choose l : ℝ) * W j * (Q (i+j-l) * B (l+1) + P (i+j+1-l) * A l)) -
      W (k-i) * Q k * b 1 -
      (∑ j ∈ Finset.Icc (k-i) k, ∑ l ∈ Finset.Icc (max 1 (i+j-k)) i,
        (i.choose l : ℝ) * W j * Q (i+j-l) * b (l+1)) -
      (∑ j ∈ Finset.Icc (k-i) (k-1), ∑ l ∈ Finset.Icc (i+j+1-k) i,
        (i.choose l : ℝ) * W j * P (i+j+1-l) * a l) +
      ∑ j ∈ Finset.Icc 1 (k-i-1), ∑ l ∈ Finset.Icc 1 i,
        W j * (((i+j).choose l : ℝ)-(i.choose l : ℝ)) *
          (Q (i+j-l) * b (l+1) + P (i+j+1-l) * a l) := by
  classical
  let L1 := fun j => ∑ l ∈ Finset.range (i+1), ((i+j).choose l : ℝ) *
    Q (i+j-l) * (B (l+1)-b (l+1))
  let L2 := fun j => ∑ l ∈ Finset.range (i+1), ((i+j).choose l : ℝ) *
    P (i+j+1-l) * (A l-a l)
  let L3 := fun j => ∑ l ∈ Finset.range j, ((i+j).choose (i+1+l) : ℝ) *
    (Q (i+j-(i+1+l)) * B (i+1+l+1) + P (i+j+1-(i+1+l)) * A (i+1+l))
  let L7 := fun j => ∑ l ∈ Finset.range i,
    (((i+j).choose (l+1) : ℝ)-(i.choose (l+1) : ℝ)) *
      (Q (i+j-(l+1)) * b (l+2) + P (i+j+1-(l+1)) * a (l+1))
  let C := fun j => if i+j = k then Q k * b 1 else 0
  let H5 := fun j => ∑ l ∈ Finset.range i, if i+j-k ≤ l+1 then
    (i.choose (l+1) : ℝ) * Q (i+j-(l+1)) * b (l+2) else 0
  let H6 := fun j => ∑ l ∈ Finset.range (i+1), if i+j+1-k ≤ l then
    (i.choose l : ℝ) * P (i+j+1-l) * a l else 0
  have he : -2 * (∑ j ∈ Finset.range (k-i), Q (i+1+j) * W j) -
      (∑ l ∈ Finset.range (i+1), (i.choose l : ℝ) *
        (a l * (∑ j ∈ Finset.range (k-(i-l+1)+1), P (i-l+1+j) * W j) +
          b (l+1) * (∑ j ∈ Finset.range (k-(i-l)+1), Q (i-l+j) * W j))) =
      (∑ j ∈ Finset.range (k-i), (L1 j+L2 j+L3 j+L7 j)*W j) +
      ∑ j ∈ Finset.Icc (k-i) k, (-C j-H5 j-H6 j)*W j := by
    rw [taylor_convolution_coefficients hi]
    simp_rw [residual_coefficient_expansion P Q A B a b hbg]
    simp only [ite_mul]
    exact sum_low_high hi _ _
  have h1 : (∑ j ∈ Finset.range (k-i), L1 j*W j) =
      ∑ j ∈ Finset.range (k-i), ∑ l ∈ Finset.range (i+1),
        ((i+j).choose l : ℝ) * W j * Q (i+j-l) * (B (l+1)-b (l+1)) := by
    simp only [L1, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro l hl
    ring
  have h2 : (∑ j ∈ Finset.range (k-i), L2 j*W j) =
      ∑ j ∈ Finset.range (k-i), ∑ l ∈ Finset.range (i+1),
        ((i+j).choose l : ℝ) * W j * P (i+j+1-l) * (A l-a l) := by
    simp only [L2, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro l hl
    ring
  have h3 : (∑ j ∈ Finset.range (k-i), L3 j*W j) =
      ∑ j ∈ Finset.Icc 1 (k-i-1), ∑ l ∈ Finset.Icc (i+1) (i+j),
        ((i+j).choose l : ℝ) * W j * (Q (i+j-l) * B (l+1) + P (i+j+1-l) * A l) := by
    rw [sum_range_remove_zero (by omega) (fun j => L3 j*W j) (by simp [L3])]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only [L3]
    rw [Finset.sum_mul, sum_background_tail i j (fun l =>
      ((i+j).choose l : ℝ) * (Q (i+j-l) * B (l+1) + P (i+j+1-l) * A l) * W j)]
    apply Finset.sum_congr rfl
    intro l hl
    ring
  have h7 : (∑ j ∈ Finset.range (k-i), L7 j*W j) =
      ∑ j ∈ Finset.Icc 1 (k-i-1), ∑ l ∈ Finset.Icc 1 i,
        W j * (((i+j).choose l : ℝ)-(i.choose l : ℝ)) *
          (Q (i+j-l) * b (l+1) + P (i+j+1-l) * a l) := by
    have hz : L7 0 * W 0 = 0 := by simp [L7]
    rw [sum_range_remove_zero (by omega) (fun j => L7 j*W j) hz]
    apply Finset.sum_congr rfl
    intro j hj
    let f := fun l =>
      (((i+j).choose l : ℝ)-(i.choose l : ℝ)) *
        (Q (i+j-l) * b (l+1) + P (i+j+1-l) * a l) * W j
    have hs : (∑ l ∈ Finset.range i, f (1+l)) = ∑ l ∈ Finset.Icc 1 i, f l := by
      simpa only [Nat.zero_add] using sum_background_tail 0 i f
    dsimp only [L7]
    rw [Finset.sum_mul]
    calc
      _ = ∑ l ∈ Finset.range i, f (1+l) := by
        apply Finset.sum_congr rfl
        intro l hl
        dsimp only [f]
        rw [show 1+l = l+1 by omega, show l+1+1 = l+2 by omega]
      _ = _ := hs
      _ = _ := by
        apply Finset.sum_congr rfl
        intro l hl
        dsimp only [f]
        ring
  have h5j (j : ℕ) : H5 j = ∑ l ∈ Finset.Icc (max 1 (i+j-k)) i,
      (i.choose l : ℝ) * Q (i+j-l) * b (l+1) := by
    simpa only [H5, Nat.add_assoc] using sum_positive_tail i (i+j-k)
      (fun l => (i.choose l : ℝ) * Q (i+j-l) * b (l+1))
  have h5 : (∑ j ∈ Finset.Icc (k-i) k, H5 j*W j) =
      ∑ j ∈ Finset.Icc (k-i) k, ∑ l ∈ Finset.Icc (max 1 (i+j-k)) i,
        (i.choose l : ℝ) * W j * Q (i+j-l) * b (l+1) := by
    simp_rw [h5j, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro l hl
    ring
  have h6j (j : ℕ) : H6 j = ∑ l ∈ Finset.Icc (i+j+1-k) i,
      (i.choose l : ℝ) * P (i+j+1-l) * a l :=
    sum_range_lower_cutoff (i+j+1-k) i _
  have h6zero : H6 k * W k = 0 := by
    rw [h6j, show i+k+1-k = i+1 by omega,
      Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self i)]
    simp
  have h6 : (∑ j ∈ Finset.Icc (k-i) k, H6 j*W j) =
      ∑ j ∈ Finset.Icc (k-i) (k-1), ∑ l ∈ Finset.Icc (i+j+1-k) i,
        (i.choose l : ℝ) * W j * P (i+j+1-l) * a l := by
    rw [sum_high_remove_top (by omega) (fun j => H6 j*W j) h6zero]
    simp_rw [h6j, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro l hl
    ring
  simp only [add_mul, sub_mul, neg_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib] at he
  have hcorner : (∑ j ∈ Finset.Icc (k-i) k, C j*W j) = Q k*b 1*W (k-i) :=
    sum_corner_coefficient hi _ _
  rw [h1,h2,h3,h7,h5,h6,hcorner] at he
  linear_combination he

end CriticalCollapse.Cm232
