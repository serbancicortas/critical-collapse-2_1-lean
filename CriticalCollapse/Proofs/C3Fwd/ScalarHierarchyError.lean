module

public import CriticalCollapse.Proofs.GtCt14d.JetAlgebra

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Finset GtCt14

/-- Graph node P53G-CONV, highest pure-u error isolation
(P52-GAPS L263–266): subtracting the exact differentiated scalar
hierarchies leaves only the highest scalar error as an unknown. All
other errors have the prescribed common factor. The reference's top
jet is bounded; the approximating highest jet is not assumed bounded. -/
theorem p53gConv_scalar_hierarchy_error (n : ℕ) (r₀ C : ℝ)
    (hr₀ : 0 < r₀) (hC : 0 ≤ C) :
    ∃ M ≥ 0, ∀ R U V P Q F R₀ U₀ V₀ P₀ Q₀ F₀ : ℕ → ℝ,
    ∀ ρ ≥ 0, r₀ ≤ R 0 →
    (∀ i ≤ n, |R i| ≤ C ∧ |U i| ≤ C ∧ |V i| ≤ C ∧ |Q i| ≤ C) →
    (∀ i ≤ n, |R₀ i| ≤ C ∧ |U₀ i| ≤ C ∧ |V₀ i| ≤ C ∧
      |P₀ i| ≤ C ∧ |Q₀ i| ≤ C ∧ |F₀ i| ≤ C) →
    (∀ i ≤ n, |R i-R₀ i| ≤ C*ρ ∧ |U i-U₀ i| ≤ C*ρ ∧
      |V i-V₀ i| ≤ C*ρ ∧ |Q i-Q₀ i| ≤ C*ρ) →
    (∀ i < n, |P i-P₀ i| ≤ C*ρ ∧ |F i-F₀ i| ≤ C*ρ) →
    2*(∑ i ∈ range (n+1), (n.choose i:ℝ)*R i*F (n-i)) =
      -(∑ i ∈ range (n+1), (n.choose i:ℝ)*U i*Q (n-i))-
        (∑ i ∈ range (n+1), (n.choose i:ℝ)*V i*P (n-i)) →
    2*(∑ i ∈ range (n+1), (n.choose i:ℝ)*R₀ i*F₀ (n-i)) =
      -(∑ i ∈ range (n+1), (n.choose i:ℝ)*U₀ i*Q₀ (n-i))-
        (∑ i ∈ range (n+1), (n.choose i:ℝ)*V₀ i*P₀ (n-i)) →
      |F n-F₀ n| ≤ M*(|P n-P₀ n|+ρ) := by
  let S : ℝ := ∑ i ∈ range n, (n.choose (i+1):ℝ)
  let D := (5+8*S)*C^2
  let M := (C+D)/(2*r₀)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i hi => Nat.cast_nonneg _)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨M,by dsimp [M]; positivity,?_⟩
  intro R U V P Q F R₀ U₀ V₀ P₀ Q₀ F₀ ρ hρ hr hb href hd hlo he he₀
  have tail (a b a₀ b₀ : ℕ → ℝ)
      (ha : ∀ i ∈ range n, |a i| ≤ C)
      (hb₀ : ∀ i ∈ range n, |b₀ i| ≤ C)
      (hda : ∀ i ∈ range n, |a i-a₀ i| ≤ C*ρ)
      (hdb : ∀ i ∈ range n, |b i-b₀ i| ≤ C*ρ) :
      |(∑ i ∈ range n, (n.choose (i+1):ℝ)*a i*b i)-
        (∑ i ∈ range n, (n.choose (i+1):ℝ)*a₀ i*b₀ i)| ≤ 2*S*C^2*ρ := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ range n, |(n.choose (i+1):ℝ)*a i*b i-
          (n.choose (i+1):ℝ)*a₀ i*b₀ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range n, (n.choose (i+1):ℝ)*(2*C^2*ρ) := by
        apply Finset.sum_le_sum
        intro i hi
        have hh := abs_mul_sub_mul_bound (ha i hi) (hb₀ i hi) (hda i hi) (hdb i hi)
        have heq : (n.choose (i+1):ℝ)*a i*b i-(n.choose (i+1):ℝ)*a₀ i*b₀ i =
            (n.choose (i+1):ℝ)*(a i*b i-a₀ i*b₀ i) := by ring
        rw [heq,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (by nlinarith only [hh]) (Nat.cast_nonneg _)
      _ = _ := by rw [← Finset.sum_mul]; dsimp [S]; ring
  have hTR := tail (fun i => R (i+1)) (fun i => F (n-(i+1)))
    (fun i => R₀ (i+1)) (fun i => F₀ (n-(i+1)))
    (fun i hi => (hb (i+1) (by have := mem_range.mp hi; omega)).1)
    (fun i hi => (href (n-(i+1)) (Nat.sub_le _ _)).2.2.2.2.2)
    (fun i hi => (hd (i+1) (by have := mem_range.mp hi; omega)).1)
    (fun i hi => (hlo (n-(i+1)) (by have := mem_range.mp hi; omega)).2)
  have hTU := tail (fun i => U (i+1)) (fun i => Q (n-(i+1)))
    (fun i => U₀ (i+1)) (fun i => Q₀ (n-(i+1)))
    (fun i hi => (hb (i+1) (by have := mem_range.mp hi; omega)).2.1)
    (fun i hi => (href (n-(i+1)) (Nat.sub_le _ _)).2.2.2.2.1)
    (fun i hi => (hd (i+1) (by have := mem_range.mp hi; omega)).2.1)
    (fun i hi => (hd (n-(i+1)) (Nat.sub_le _ _)).2.2.2)
  have hTV := tail (fun i => V (i+1)) (fun i => P (n-(i+1)))
    (fun i => V₀ (i+1)) (fun i => P₀ (n-(i+1)))
    (fun i hi => (hb (i+1) (by have := mem_range.mp hi; omega)).2.2.1)
    (fun i hi => (href (n-(i+1)) (Nat.sub_le _ _)).2.2.2.1)
    (fun i hi => (hd (i+1) (by have := mem_range.mp hi; omega)).2.2.1)
    (fun i hi => (hlo (n-(i+1)) (by have := mem_range.mp hi; omega)).1)
  let TR := (∑ i ∈ range n, (n.choose (i+1):ℝ)*R (i+1)*F (n-(i+1)))-
    (∑ i ∈ range n, (n.choose (i+1):ℝ)*R₀ (i+1)*F₀ (n-(i+1)))
  let TU := (∑ i ∈ range n, (n.choose (i+1):ℝ)*U (i+1)*Q (n-(i+1)))-
    (∑ i ∈ range n, (n.choose (i+1):ℝ)*U₀ (i+1)*Q₀ (n-(i+1)))
  let TV := (∑ i ∈ range n, (n.choose (i+1):ℝ)*V (i+1)*P (n-(i+1)))-
    (∑ i ∈ range n, (n.choose (i+1):ℝ)*V₀ (i+1)*P₀ (n-(i+1)))
  change |TR| ≤ _ at hTR
  change |TU| ≤ _ at hTU
  change |TV| ≤ _ at hTV
  have hRtop : |2*(R 0-R₀ 0)*F₀ n| ≤ 2*C^2*ρ := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hh := mul_le_mul (hd 0 (Nat.zero_le n)).1 (href n le_rfl).2.2.2.2.2
      (abs_nonneg _) (mul_nonneg hC hρ)
    nlinarith only [hh]
  have hVtop : |(V 0-V₀ 0)*P₀ n| ≤ C^2*ρ := by
    rw [abs_mul]
    have hh := mul_le_mul (hd 0 (Nat.zero_le n)).2.2.1 (href n le_rfl).2.2.2.1
      (abs_nonneg _) (mul_nonneg hC hρ)
    nlinarith only [hh]
  have hUtop : |U 0*Q n-U₀ 0*Q₀ n| ≤ 2*C^2*ρ := by
    have hh := abs_mul_sub_mul_bound (hb 0 (Nat.zero_le n)).2.1 (href n le_rfl).2.2.2.2.1
      (hd 0 (Nat.zero_le n)).2.1 (hd n le_rfl).2.2.2
    nlinarith only [hh]
  have hPtop : |V 0*(P n-P₀ n)| ≤ C*|P n-P₀ n| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hb 0 (Nat.zero_le n)).2.2.1 (abs_nonneg _)
  rw [Finset.sum_range_succ',Finset.sum_range_succ',Finset.sum_range_succ'] at he he₀
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero] at he he₀
  have hid : 2*R 0*(F n-F₀ n) =
      -(V 0*(P n-P₀ n))-(V 0-V₀ 0)*P₀ n-
      (U 0*Q n-U₀ 0*Q₀ n)-2*(R 0-R₀ 0)*F₀ n-TU-TV-2*TR := by
    dsimp [TR,TU,TV]
    linear_combination he-he₀
  have ha : |2*R 0*(F n-F₀ n)| ≤ C*|P n-P₀ n|+D*ρ := by
    rw [hid]
    have h1 := abs_sub (-(V 0*(P n-P₀ n))) ((V 0-V₀ 0)*P₀ n)
    have h2 := abs_sub (-(V 0*(P n-P₀ n))-(V 0-V₀ 0)*P₀ n) (U 0*Q n-U₀ 0*Q₀ n)
    have h3 := abs_sub (-(V 0*(P n-P₀ n))-(V 0-V₀ 0)*P₀ n-
      (U 0*Q n-U₀ 0*Q₀ n)) (2*(R 0-R₀ 0)*F₀ n)
    have h4 := abs_sub (-(V 0*(P n-P₀ n))-(V 0-V₀ 0)*P₀ n-
      (U 0*Q n-U₀ 0*Q₀ n)-2*(R 0-R₀ 0)*F₀ n) TU
    have h5 := abs_sub (-(V 0*(P n-P₀ n))-(V 0-V₀ 0)*P₀ n-
      (U 0*Q n-U₀ 0*Q₀ n)-2*(R 0-R₀ 0)*F₀ n-TU) TV
    have h6 := abs_sub (-(V 0*(P n-P₀ n))-(V 0-V₀ 0)*P₀ n-
      (U 0*Q n-U₀ 0*Q₀ n)-2*(R 0-R₀ 0)*F₀ n-TU-TV) (2*TR)
    simp only [abs_neg] at h1
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h6
    dsimp only [D]
    nlinarith only [h1,h2,h3,h4,h5,h6,hPtop,hVtop,hUtop,hRtop,hTR,hTU,hTV]
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (hr₀.trans_le hr)] at ha
  have hb' : 2*r₀*|F n-F₀ n| ≤ C*|P n-P₀ n|+D*ρ := by
    nlinarith [abs_nonneg (F n-F₀ n)]
  dsimp only [M]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity : 0 < 2*r₀)).mpr
  nlinarith [mul_nonneg hD (abs_nonneg (P n-P₀ n)),mul_nonneg hC hρ]

end CriticalCollapse.C3Fwd
