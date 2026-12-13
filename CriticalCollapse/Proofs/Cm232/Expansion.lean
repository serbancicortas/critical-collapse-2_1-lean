module

public import CriticalCollapse.Proofs.Cm232.TaylorJets

@[expose] public section
namespace CriticalCollapse.Cm232
open Set

/-- Graph node P:renormalized-phi-lemma#commuted-equation-identity
(L2026–2031): extending a differentiated Taylor sum by zero preserves its
exact coefficient range. This is finite polynomial algebra only. -/
theorem shifted_sum_extend {k n : ℕ} (hn : n ≤ k) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range (k-n+1), f j) =
      ∑ j ∈ Finset.range (k+1), if n+j ≤ k then f j else 0 := by
  classical
  calc
    _ = ∑ j ∈ Finset.range (k-n+1), if n+j ≤ k then f j else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [ite_eq_left (by have := Finset.mem_range.mp hj; omega)]
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j hj hjn
      rw [ite_eq_right (by
        have hh : ¬j < k-n+1 := by simpa only [Finset.mem_range] using hjn
        omega)]

/-- Graph node P:renormalized-phi-lemma#commuted-equation-identity
(L2026–2028, L2031): for each low Taylor power, subtracting the background
commuted equation gives precisely the two coefficient differences, the
higher-background-jet sum, and the binomial correction in the source. -/
theorem residual_low_coefficient (i j : ℕ) (P Q A B a b : ℕ → ℝ)
    (hbg : 2 * Q (i+j+1) +
      ∑ l ∈ Finset.range (i+j+1), ((i+j).choose l : ℝ) *
        (Q (i+j-l) * B (l+1) + P (i+j+1-l) * A l) = 0) :
    -2 * Q (i+j+1) -
      ∑ l ∈ Finset.range (i+1), (i.choose l : ℝ) *
        (Q (i+j-l) * b (l+1) + P (i+j+1-l) * a l) =
      (∑ l ∈ Finset.range (i+1), ((i+j).choose l : ℝ) *
        Q (i+j-l) * (B (l+1)-b (l+1))) +
      (∑ l ∈ Finset.range (i+1), ((i+j).choose l : ℝ) *
        P (i+j+1-l) * (A l-a l)) +
      (∑ l ∈ Finset.range j, ((i+j).choose (i+1+l) : ℝ) *
        (Q (i+j-(i+1+l)) * B (i+1+l+1) + P (i+j+1-(i+1+l)) * A (i+1+l))) +
      ∑ l ∈ Finset.range i, (((i+j).choose (l+1) : ℝ) - (i.choose (l+1) : ℝ)) *
        (Q (i+j-(l+1)) * b (l+2) + P (i+j+1-(l+1)) * a (l+1)) := by
  have hs : (∑ l ∈ Finset.range (i+j+1), ((i+j).choose l : ℝ) *
      (Q (i+j-l) * B (l+1) + P (i+j+1-l) * A l)) =
      (∑ l ∈ Finset.range (i+1), ((i+j).choose l : ℝ) *
        (Q (i+j-l) * B (l+1) + P (i+j+1-l) * A l)) +
      ∑ l ∈ Finset.range j, ((i+j).choose (i+1+l) : ℝ) *
        (Q (i+j-(i+1+l)) * B (i+1+l+1) + P (i+j+1-(i+1+l)) * A (i+1+l)) := by
    rw [show i+j+1 = (i+1)+j by omega, Finset.sum_range_add]
  have ha : (∑ l ∈ Finset.range (i+1), ((i+j).choose l : ℝ) *
      (Q (i+j-l) * B (l+1) + P (i+j+1-l) * A l)) =
      (∑ l ∈ Finset.range (i+1), ((i+j).choose l : ℝ) *
        Q (i+j-l) * (B (l+1)-b (l+1))) +
      (∑ l ∈ Finset.range (i+1), ((i+j).choose l : ℝ) *
        P (i+j+1-l) * (A l-a l)) +
      (∑ l ∈ Finset.range (i+1), (((i+j).choose l : ℝ)-(i.choose l : ℝ)) *
        (Q (i+j-l) * b (l+1) + P (i+j+1-l) * a l)) +
      ∑ l ∈ Finset.range (i+1), (i.choose l : ℝ) *
        (Q (i+j-l) * b (l+1) + P (i+j+1-l) * a l) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    ring
  have hz : (∑ l ∈ Finset.range (i+1), (((i+j).choose l : ℝ)-(i.choose l : ℝ)) *
      (Q (i+j-l) * b (l+1) + P (i+j+1-l) * a l)) =
      ∑ l ∈ Finset.range i, (((i+j).choose (l+1) : ℝ)-(i.choose (l+1) : ℝ)) *
        (Q (i+j-(l+1)) * b (l+2) + P (i+j+1-(l+1)) * a (l+1)) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, sub_self, zero_mul, add_zero, Nat.add_assoc]
  rw [hz] at ha
  rw [hs] at hbg
  linarith

/-- Graph node P:renormalized-phi-lemma#commuted-equation-identity
(L2026–2031): interchange the two finite Taylor sums and collect equal
powers. The inequalities are the exact degree cutoffs of the source. -/
theorem taylor_convolution_coefficients {k i : ℕ} (hi : i+1 ≤ k)
    (P Q a b W : ℕ → ℝ) :
    -2 * (∑ j ∈ Finset.range (k-i), Q (i+1+j) * W j) -
      (∑ l ∈ Finset.range (i+1), (i.choose l : ℝ) *
        (a l * (∑ j ∈ Finset.range (k-(i-l+1)+1), P (i-l+1+j) * W j) +
          b (l+1) * (∑ j ∈ Finset.range (k-(i-l)+1), Q (i-l+j) * W j))) =
      ∑ j ∈ Finset.range (k+1),
        ((if i+j < k then -2 * Q (i+j+1) else 0) -
          ∑ l ∈ Finset.range (i+1),
            ((if i+j-l ≤ k then (i.choose l : ℝ) * Q (i+j-l) * b (l+1) else 0) +
              (if i+j+1-l ≤ k then (i.choose l : ℝ) * P (i+j+1-l) * a l else 0))) * W j := by
  classical
  have hQ : (∑ j ∈ Finset.range (k-i), Q (i+1+j) * W j) =
      ∑ j ∈ Finset.range (k+1), if i+j < k then Q (i+j+1) * W j else 0 := by
    have hh := shifted_sum_extend hi (fun j => Q (i+1+j) * W j)
    rw [show k-(i+1)+1 = k-i by omega] at hh
    rw [hh]
    apply Finset.sum_congr rfl
    intro j hj
    rw [show i+1+j = i+j+1 by omega]
    congr 1
  have hinner (l : ℕ) (hl : l ∈ Finset.range (i+1)) :
      (i.choose l : ℝ) *
        (a l * (∑ j ∈ Finset.range (k-(i-l+1)+1), P (i-l+1+j) * W j) +
          b (l+1) * (∑ j ∈ Finset.range (k-(i-l)+1), Q (i-l+j) * W j)) =
      ∑ j ∈ Finset.range (k+1),
        ((if i+j-l ≤ k then (i.choose l : ℝ) * Q (i+j-l) * b (l+1) else 0) +
          (if i+j+1-l ≤ k then (i.choose l : ℝ) * P (i+j+1-l) * a l else 0)) * W j := by
    have hli : l ≤ i := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hl
    rw [shifted_sum_extend (show i-l+1 ≤ k by omega),
      shifted_sum_extend (show i-l ≤ k by omega)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [show i-l+1+j = i+j+1-l by omega, show i-l+j = i+j-l by omega]
    split_ifs <;> ring
  have haux : (∑ l ∈ Finset.range (i+1), (i.choose l : ℝ) *
      (a l * (∑ j ∈ Finset.range (k-(i-l+1)+1), P (i-l+1+j) * W j) +
        b (l+1) * (∑ j ∈ Finset.range (k-(i-l)+1), Q (i-l+j) * W j))) =
      ∑ j ∈ Finset.range (k+1),
        (∑ l ∈ Finset.range (i+1),
          ((if i+j-l ≤ k then (i.choose l : ℝ) * Q (i+j-l) * b (l+1) else 0) +
            (if i+j+1-l ≤ k then (i.choose l : ℝ) * P (i+j+1-l) * a l else 0))) * W j := by
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    simp only [Finset.sum_mul]
  rw [hQ,haux, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs <;> ring

/-- Graph node P:renormalized-phi-lemma#commuted-equation-identity
(L2029–2030): at high powers only the three source Taylor-tail terms
remain; the lower summation limits are exactly the degree constraints. -/
theorem residual_high_coefficient {k i j : ℕ} (hhigh : k ≤ i+j)
    (P Q a b : ℕ → ℝ) :
    -(∑ l ∈ Finset.range (i+1),
      ((if i+j-l ≤ k then (i.choose l : ℝ) * Q (i+j-l) * b (l+1) else 0) +
        (if i+j+1-l ≤ k then (i.choose l : ℝ) * P (i+j+1-l) * a l else 0))) =
      -(if i+j = k then Q k * b 1 else 0) -
      (∑ l ∈ Finset.range i, if i+j-k ≤ l+1 then
        (i.choose (l+1) : ℝ) * Q (i+j-(l+1)) * b (l+2) else 0) -
      ∑ l ∈ Finset.range (i+1), if i+j+1-k ≤ l then
        (i.choose l : ℝ) * P (i+j+1-l) * a l else 0 := by
  classical
  have hQ : (∑ l ∈ Finset.range (i+1),
      if i+j-l ≤ k then (i.choose l : ℝ) * Q (i+j-l) * b (l+1) else 0) =
      (if i+j = k then Q k * b 1 else 0) +
      ∑ l ∈ Finset.range i, if i+j-k ≤ l+1 then
        (i.choose (l+1) : ℝ) * Q (i+j-(l+1)) * b (l+2) else 0 := by
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.zero_add]
    have hz : (if i+j ≤ k then Q (i+j) * b 1 else 0) =
        if i+j = k then Q k * b 1 else 0 := by
      split_ifs with h₁ h₂ h₂
      · rw [h₂]
      · omega
      · omega
      · rfl
    rw [hz, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro l hl
    have hli : l < i := Finset.mem_range.mp hl
    rw [show l+1+1 = l+2 by omega]
    simp only [show (i+j-(l+1) ≤ k) ↔ (i+j-k ≤ l+1) by omega]
  have hP : (∑ l ∈ Finset.range (i+1),
      if i+j+1-l ≤ k then (i.choose l : ℝ) * P (i+j+1-l) * a l else 0) =
      ∑ l ∈ Finset.range (i+1), if i+j+1-k ≤ l then
        (i.choose l : ℝ) * P (i+j+1-l) * a l else 0 := by
    apply Finset.sum_congr rfl
    intro l hl
    have hli : l ≤ i := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hl
    simp only [show (i+j+1-l ≤ k) ↔ (i+j+1-k ≤ l) by omega]
  rw [Finset.sum_add_distrib, hQ,hP]
  ring

/-- Graph node P:renormalized-phi-lemma#commuted-equation-identity
(L2026–2031): the full source coefficient identity, with the seven
displayed contributions grouped by their common Taylor power. Empty
index ranges encode exactly the source's zero endpoint sums. -/
theorem residual_coefficient_expansion {k i j : ℕ}
    (P Q A B a b : ℕ → ℝ)
    (hbg : ∀ n < k, 2 * Q (n+1) +
      ∑ l ∈ Finset.range (n+1), (n.choose l : ℝ) *
        (Q (n-l) * B (l+1) + P (n+1-l) * A l) = 0) :
    (if i+j < k then -2 * Q (i+j+1) else 0) -
      (∑ l ∈ Finset.range (i+1),
        ((if i+j-l ≤ k then (i.choose l : ℝ) * Q (i+j-l) * b (l+1) else 0) +
          (if i+j+1-l ≤ k then (i.choose l : ℝ) * P (i+j+1-l) * a l else 0))) =
      if i+j < k then
        (∑ l ∈ Finset.range (i+1), ((i+j).choose l : ℝ) *
          Q (i+j-l) * (B (l+1)-b (l+1))) +
        (∑ l ∈ Finset.range (i+1), ((i+j).choose l : ℝ) *
          P (i+j+1-l) * (A l-a l)) +
        (∑ l ∈ Finset.range j, ((i+j).choose (i+1+l) : ℝ) *
          (Q (i+j-(i+1+l)) * B (i+1+l+1) + P (i+j+1-(i+1+l)) * A (i+1+l))) +
        (∑ l ∈ Finset.range i, (((i+j).choose (l+1) : ℝ) - (i.choose (l+1) : ℝ)) *
          (Q (i+j-(l+1)) * b (l+2) + P (i+j+1-(l+1)) * a (l+1)))
      else
        -(if i+j = k then Q k * b 1 else 0) -
        (∑ l ∈ Finset.range i, if i+j-k ≤ l+1 then
          (i.choose (l+1) : ℝ) * Q (i+j-(l+1)) * b (l+2) else 0) -
        ∑ l ∈ Finset.range (i+1), if i+j+1-k ≤ l then
          (i.choose l : ℝ) * P (i+j+1-l) * a l else 0 := by
  classical
  by_cases hj : i+j < k
  · simp only [hj, ite_true]
    have he : (∑ l ∈ Finset.range (i+1),
        ((if i+j-l ≤ k then (i.choose l : ℝ) * Q (i+j-l) * b (l+1) else 0) +
          (if i+j+1-l ≤ k then (i.choose l : ℝ) * P (i+j+1-l) * a l else 0))) =
        ∑ l ∈ Finset.range (i+1), (i.choose l : ℝ) *
          (Q (i+j-l) * b (l+1) + P (i+j+1-l) * a l) := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [ite_eq_left (by omega : i+j-l ≤ k), ite_eq_left (by omega : i+j+1-l ≤ k)]
      ring
    rw [he]
    exact residual_low_coefficient i j P Q A B a b (hbg (i+j) hj)
  · simp only [hj, ite_false, zero_sub]
    exact residual_high_coefficient (by omega) P Q a b

/-- Graph node P:renormalized-phi-lemma#commuted-equation-identity
(L2029–2031): converting a lower cutoff on a finite range to the source's
closed integer summation interval. -/
theorem sum_range_lower_cutoff (m n : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range (n+1), if m ≤ j then f j else 0) =
      ∑ j ∈ Finset.Icc m n, f j := by
  classical
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  · intro j hj
    rfl

/-- Graph node P:renormalized-phi-lemma#commuted-equation-identity
(L2026–2031): split the Taylor powers at the source threshold k-i. -/
theorem sum_low_high {k i : ℕ} (hi : i+1 ≤ k) (L H : ℕ → ℝ) :
    (∑ j ∈ Finset.range (k+1), if i+j < k then L j else H j) =
      (∑ j ∈ Finset.range (k-i), L j) + ∑ j ∈ Finset.Icc (k-i) k, H j := by
  classical
  have he : ∀ j, (if i+j < k then L j else H j) =
      (if i+1+j ≤ k then L j else 0) + (if k-i ≤ j then H j else 0) := by
    intro j
    split_ifs <;> first | omega | ring
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← shifted_sum_extend hi L,
    show k-(i+1)+1 = k-i by omega, sum_range_lower_cutoff]

/-- Graph node P:renormalized-phi-lemma#commuted-equation-identity
(L2028, L2031): removing a zero constant coefficient gives the source
outer summation starting at one. -/
theorem sum_range_remove_zero {m : ℕ} (hm : 1 ≤ m) (f : ℕ → ℝ) (hf : f 0 = 0) :
    (∑ j ∈ Finset.range m, f j) = ∑ j ∈ Finset.Icc 1 (m-1), f j := by
  symm
  apply Finset.sum_subset
  · intro j hj
    have hh := Finset.mem_Icc.mp hj
    apply Finset.mem_range.mpr
    omega
  · intro j hj hjn
    have hh := Finset.mem_range.mp hj
    have hh' : ¬(1 ≤ j ∧ j ≤ m-1) := by simpa only [Finset.mem_Icc] using hjn
    have he : j = 0 := by omega
    simpa only [he] using hf

/-- Graph node P:renormalized-phi-lemma#commuted-equation-identity
(L2028): the shifted finite range is exactly the printed inner interval. -/
theorem sum_background_tail (i j : ℕ) (f : ℕ → ℝ) :
    (∑ l ∈ Finset.range j, f (i+1+l)) = ∑ l ∈ Finset.Icc (i+1) (i+j), f l := by
  have he : Finset.Icc (i+1) (i+j) = Finset.Ico (i+1) (i+1+j) := by
    ext l
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [he, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]

/-- Graph node P:renormalized-phi-lemma#commuted-equation-identity
(L2029): the positive-index Taylor tail has lower limit max(1,i+j-k). -/
theorem sum_positive_tail (i n : ℕ) (f : ℕ → ℝ) :
    (∑ l ∈ Finset.range i, if n ≤ l+1 then f (l+1) else 0) =
      ∑ l ∈ Finset.Icc (max 1 n) i, f l := by
  classical
  rw [← sum_range_lower_cutoff, Finset.sum_range_succ']
  simp only [show ¬max 1 n ≤ 0 by omega, ite_false, add_zero]
  apply Finset.sum_congr rfl
  intro l hl
  simp only [show (max 1 n ≤ l+1) ↔ (n ≤ l+1) by omega]

/-- Graph node P:renormalized-phi-lemma#commuted-equation-identity
(L2029): the isolated highest Taylor coefficient occurs at exactly j=k-i. -/
theorem sum_corner_coefficient {k i : ℕ} (hi : i+1 ≤ k) (c : ℝ) (W : ℕ → ℝ) :
    (∑ j ∈ Finset.Icc (k-i) k, (if i+j = k then c else 0) * W j) = c * W (k-i) := by
  classical
  rw [Finset.sum_eq_single (k-i)]
  · rw [ite_eq_left (by omega : i+(k-i) = k)]
  · intro j hj hjn
    rw [ite_eq_right (by omega : ¬i+j = k), zero_mul]
  · intro hnot
    exact (hnot (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)).elim

/-- Graph node P:renormalized-phi-lemma#commuted-equation-identity
(L2030): a zero highest coefficient changes the upper limit k to k-1. -/
theorem sum_high_remove_top {k m : ℕ} (hk : 1 ≤ k) (f : ℕ → ℝ) (hf : f k = 0) :
    (∑ j ∈ Finset.Icc m k, f j) = ∑ j ∈ Finset.Icc m (k-1), f j := by
  symm
  apply Finset.sum_subset
  · intro j hj
    have hh := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨hh.1,by omega⟩
  · intro j hj hjn
    have hh := Finset.mem_Icc.mp hj
    have hh' : ¬(m ≤ j ∧ j ≤ k-1) := by simpa only [Finset.mem_Icc] using hjn
    have he : j = k := by omega
    simpa only [he] using hf

end CriticalCollapse.Cm232
