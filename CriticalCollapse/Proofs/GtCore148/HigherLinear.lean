module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.GtCore148
open Finset

/-- Graph node GT-22#higher-order-induction:
the differentiated scalar equation is linear in its highest pure jet.
This numerical isolation lemma bounds the source jet F(n) by M(1+|P(n)|)
from the exact finite Leibniz hierarchy and lower-jet bounds. M is chosen
from n,r₀,C before all jet sequences. The actual geometric hierarchy is
provided by landed GT-20; this lemma does not assert the remaining owner
transport step. -/
theorem gt22_scalarHierarchy_linear_bound (n : ℕ) (r₀ C : ℝ)
    (hr₀ : 0 < r₀) (hC : 0 ≤ C) :
    ∃ M ≥ 0, ∀ R U V P Q F : ℕ → ℝ,
      r₀ ≤ R 0 →
      (∀ i ≤ n, |R i| ≤ C ∧ |U i| ≤ C ∧ |V i| ≤ C ∧ |Q i| ≤ C) →
      (∀ i < n, |P i| ≤ C ∧ |F i| ≤ C) →
      2*(∑ i ∈ range (n+1), (n.choose i : ℝ)*R i*F (n-i)) =
        -(∑ i ∈ range (n+1), (n.choose i : ℝ)*U i*Q (n-i))-
          (∑ i ∈ range (n+1), (n.choose i : ℝ)*V i*P (n-i)) →
      |F n| ≤ M*(1+|P n|) := by
  let S : ℝ := ∑ i ∈ range n, (n.choose (i+1) : ℝ)
  let K := (1+4*S)*C^2
  let M := (C+K)/(2*r₀)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨M,hM,?_⟩
  intro R U V P Q F hR hb hlo heq
  have btail (f g : ℕ → ℝ)
      (hf : ∀ i ∈ range n, |f i| ≤ C) (hg : ∀ i ∈ range n, |g i| ≤ C) :
      |∑ i ∈ range n, (n.choose (i+1) : ℝ)*f i*g i| ≤ S*C^2 := by
    calc _ ≤ ∑ i ∈ range n, |(n.choose (i+1) : ℝ)*f i*g i| := abs_sum_le_sum_abs _ _
         _ ≤ ∑ i ∈ range n, (n.choose (i+1) : ℝ)*C^2 := by
           apply Finset.sum_le_sum
           intro i hi
           rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
           calc _ = (n.choose (i+1) : ℝ)*(|f i| *|g i|) := by ring
                _ ≤ (n.choose (i+1) : ℝ)*(C*C) := mul_le_mul_of_nonneg_left
                  (mul_le_mul (hf i hi) (hg i hi) (abs_nonneg _) hC) (Nat.cast_nonneg _)
                _ = _ := by ring
         _ = S*C^2 := by rw [← Finset.sum_mul]
  have bR := btail (fun i => R (i+1)) (fun i => F (n-(i+1)))
    (fun i hi => (hb (i+1) (by have := mem_range.mp hi; omega)).1)
    (fun i hi => (hlo (n-(i+1)) (by have := mem_range.mp hi; omega)).2)
  have bU := btail (fun i => U (i+1)) (fun i => Q (n-(i+1)))
    (fun i hi => (hb (i+1) (by have := mem_range.mp hi; omega)).2.1)
    (fun i _ => (hb (n-(i+1)) (Nat.sub_le _ _)).2.2.2)
  have bV := btail (fun i => V (i+1)) (fun i => P (n-(i+1)))
    (fun i hi => (hb (i+1) (by have := mem_range.mp hi; omega)).2.2.1)
    (fun i hi => (hlo (n-(i+1)) (by have := mem_range.mp hi; omega)).1)
  let T₁ := ∑ i ∈ range n, (n.choose (i+1) : ℝ)*R (i+1)*F (n-(i+1))
  let T₂ := ∑ i ∈ range n, (n.choose (i+1) : ℝ)*U (i+1)*Q (n-(i+1))
  let T₃ := ∑ i ∈ range n, (n.choose (i+1) : ℝ)*V (i+1)*P (n-(i+1))
  have hT₁ : |T₁| ≤ S*C^2 := bR
  have hT₂ : |T₂| ≤ S*C^2 := bU
  have hT₃ : |T₃| ≤ S*C^2 := bV
  have hUQ : |U 0*Q n| ≤ C^2 := by
    rw [abs_mul]
    calc _ ≤ C*C := mul_le_mul (hb 0 (Nat.zero_le n)).2.1 (hb n le_rfl).2.2.2 (abs_nonneg _) hC
         _ = _ := by ring
  have hVP : |V 0*P n| ≤ C*|P n| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hb 0 (Nat.zero_le n)).2.2.1 (abs_nonneg _)
  rw [Finset.sum_range_succ',Finset.sum_range_succ',Finset.sum_range_succ'] at heq
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero] at heq
  change 2*(T₁+R 0*F n)= -(T₂+U 0*Q n)-(T₃+V 0*P n) at heq
  have he : 2*R 0*F n= -(V 0*P n)-(U 0*Q n)-T₂-T₃-2*T₁ := by linarith only [heq]
  have ha : |2*R 0*F n| ≤ C*|P n|+K := by
    rw [he]
    have h1 := abs_sub (-(V 0*P n)) (U 0*Q n)
    have h2 := abs_sub (-(V 0*P n)-(U 0*Q n)) T₂
    have h3 := abs_sub (-(V 0*P n)-(U 0*Q n)-T₂) T₃
    have h4 := abs_sub (-(V 0*P n)-(U 0*Q n)-T₂-T₃) (2*T₁)
    simp only [abs_neg] at h1
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h4
    dsimp [K]
    nlinarith only [h1,h2,h3,h4,hUQ,hVP,hT₁,hT₂,hT₃]
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (hr₀.trans_le hR)] at ha
  have hb' : 2*r₀*|F n| ≤ C*|P n|+K := by nlinarith [abs_nonneg (F n)]
  have hd : 0 < 2*r₀ := by positivity
  dsimp [M]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hd).mpr
  nlinarith [mul_nonneg hK (abs_nonneg (P n))]

end CriticalCollapse.GtCore148
