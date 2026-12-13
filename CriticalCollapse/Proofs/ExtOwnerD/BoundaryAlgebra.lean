module

public import CriticalCollapse.Proofs.Fb241.Convolution
public import CriticalCollapse.Proofs.Bnc04b.RadiusJets

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set

/-- Graph node P52P-MIX: the finite
Leibniz convolution preserves the source normal-jet scales. -/
theorem boundary_convolution_bound {n : ℕ} {A B t : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 ≤ t) (f g : ℕ → ℝ)
    (hf : ∀ j ≤ n, |f j| ≤ A*t^j)
    (hg : ∀ j ≤ n, |g j| ≤ B*t^j) :
    |Bnc04b.auxiliaryJetProduct n f g| ≤ (2:ℝ)^n*A*B*t^n := by
  have h := (Fb241.p52gLr_convolution hA hB (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (0:ℝ) ≤ 1) ht (by norm_num : (0:ℝ) ≤ 0) f g f g
    (by simpa using hf) (by simpa using hg) (by simpa using hf)
    (by simpa using hg) (by intro j hj; simp) (by intro j hj; simp)).1
  simpa only [Bnc04b.auxiliaryJetProduct,mul_one] using h

/-- Graph node P52P-MIX: the
undivided scalar equation bounds all mixed jets by a finite induction.
Only the boundary radius lower bound and pure/mixed lower-order source
weights are used. The constant precedes the scales and all jets. -/
theorem boundary_scalar_sequence_bound (k : ℕ) (C R : ℝ)
    (hC : 1 ≤ C) (hR : 0 ≤ R) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ x t : ℝ, 0 < x → 0 < t →
    ∀ r rU f g : ℕ → ℝ,
    x/C ≤ r 0 →
    (∀ i ≤ k, |r i| ≤ C*x*t^i) →
    (∀ i ≤ k, |rU i| ≤ R*t^i) →
    (∀ i : ℕ, 1 ≤ i → i ≤ k → |f i| ≤ C*t^i) →
    |g 0| ≤ C/x →
    (∀ n, n+1 ≤ k →
      2*Bnc04b.auxiliaryJetProduct n r (fun i => g (i+1)) =
        -Bnc04b.auxiliaryJetProduct n rU (fun i => f (i+1)) -
          Bnc04b.auxiliaryJetProduct n (fun i => r (i+1)) g) →
    ∀ i ≤ k, |g i| ≤ (Q/x)*t^i := by
  let M := C+1
  let B := 1+(2:ℝ)^k*C*C*(R+3*C)
  have hCp : 0 < C := by linarith
  have hM : 0 < M := by dsimp [M]; linarith
  have hB : 1 ≤ B := by
    have hh : 0 ≤ (2:ℝ)^k*C*C*(R+3*C) := by positivity
    dsimp only [B]
    linarith
  have hBp : 0 < B := by linarith
  refine ⟨M*B^k,by positivity,?_⟩
  intro x t hx ht r rU f g hr0 hr hrU hf hg0 heq
  have hg : ∀ i ≤ k, |g i| ≤ (M*B^i/x)*t^i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hik
      cases i with
      | zero => simpa [M] using hg0.trans (by gcongr; linarith : C/x ≤ (C+1)/x)
      | succ n =>
        have hn : n ≤ k := by omega
        have hBn : 1 ≤ B^n := one_le_pow₀ hB
        have hQ : 1 ≤ M*B^n := by dsimp [M]; nlinarith
        have hprev : ∀ j ≤ n, |g j| ≤ (M*B^n/x)*t^j := by
          intro j hj
          apply (ih j (by omega) (by omega)).trans
          gcongr
        have h1 := boundary_convolution_bound (n := n) hR (by positivity : 0 ≤ C*t) ht.le
          rU (fun j => f (j+1)) (fun j hj => hrU j (by omega))
          (by intro j hj; simpa only [pow_succ,mul_assoc,mul_comm,mul_left_comm] using hf (j+1) (by omega) (by omega))
        have h2 := boundary_convolution_bound (n := n) (by positivity : 0 ≤ C*x*t)
          (by positivity : 0 ≤ M*B^n/x) ht.le (fun j => r (j+1)) g
          (by intro j hj; simpa only [pow_succ,mul_assoc,mul_comm,mul_left_comm] using hr (j+1) (by omega)) hprev
        have hlow : |∑ j ∈ Finset.range n, (n.choose (j+1):ℝ)*r (j+1)*g (n-j)| ≤
            (2:ℝ)^n*C*(M*B^n)*t^(n+1) := by
          calc
            _ ≤ ∑ j ∈ Finset.range n, |(n.choose (j+1):ℝ)*r (j+1)*g (n-j)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j ∈ Finset.range n, (n.choose (j+1):ℝ)*(C*(M*B^n)*t^(n+1)) := by
              apply Finset.sum_le_sum
              intro j hj
              have hjn : j+1 ≤ n := by have := Finset.mem_range.mp hj; omega
              rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
              have hb := mul_le_mul (hr (j+1) (by omega)) (hprev (n-j) (by omega))
                (abs_nonneg _) (by positivity)
              have hp : t^(j+1)*t^(n-j) = t^(n+1) := by
                rw [← pow_add]; congr 1; omega
              have hh : |r (j+1)| * |g (n-j)| ≤ C*(M*B^n)*t^(n+1) := by
                apply hb.trans_eq
                calc
                  _ = C*(M*B^n)*(t^(j+1)*t^(n-j)) := by field_simp
                  _ = _ := by rw [hp]
              simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (n.choose (j+1)))
            _ ≤ ∑ j ∈ Finset.range n, (n.choose (j+1):ℝ)*(C*(M*B^n)*t^(n+1)) +
                C*(M*B^n)*t^(n+1) := le_add_of_nonneg_right (by positivity)
            _ = (2:ℝ)^n*C*(M*B^n)*t^(n+1) := by
              rw [← Finset.sum_mul,← add_one_mul]
              have hc : (∑ j ∈ Finset.range n, (n.choose (j+1):ℝ))+1 = (2:ℝ)^n := by
                have hh : (∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)) = (2:ℝ)^n := by exact_mod_cast Nat.sum_range_choose n
                rw [Finset.sum_range_succ'] at hh
                simpa using hh
              rw [hc]; ring
        have hsplit : Bnc04b.auxiliaryJetProduct n r (fun i => g (i+1)) =
            r 0*g (n+1)+∑ j ∈ Finset.range n, (n.choose (j+1):ℝ)*r (j+1)*g (n-j) := by
          unfold Bnc04b.auxiliaryJetProduct
          rw [Finset.sum_range_succ']
          simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero]
          rw [add_comm]
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          have := Finset.mem_range.mp hj
          congr 2
          omega
        have he : 2*r 0*g (n+1) =
            -Bnc04b.auxiliaryJetProduct n rU (fun i => f (i+1)) -
            Bnc04b.auxiliaryJetProduct n (fun i => r (i+1)) g -
            2*(∑ j ∈ Finset.range n, (n.choose (j+1):ℝ)*r (j+1)*g (n-j)) := by
          have hh := heq n (by omega)
          rw [hsplit] at hh
          linarith
        have hrpos : 0 < r 0 := (div_pos hx hCp).trans_le hr0
        have habs : 2*r 0*|g (n+1)| ≤
            (2:ℝ)^n*C*(R+3*(M*B^n))*t^(n+1) := by
          have hh := congrArg abs he
          rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos hrpos] at hh
          rw [hh]
          have h1' : |Bnc04b.auxiliaryJetProduct n rU (fun j => f (j+1))| ≤
              (2:ℝ)^n*R*C*t^(n+1) := by simpa only [pow_succ,mul_assoc,mul_comm,mul_left_comm] using h1
          have h2' : |Bnc04b.auxiliaryJetProduct n (fun j => r (j+1)) g| ≤
              (2:ℝ)^n*C*(M*B^n)*t^(n+1) := h2.trans_eq (by rw [pow_succ]; field_simp)
          calc
            _ ≤ |-Bnc04b.auxiliaryJetProduct n rU (fun i => f (i+1)) -
                Bnc04b.auxiliaryJetProduct n (fun i => r (i+1)) g| +
                |2*(∑ j ∈ Finset.range n, (n.choose (j+1):ℝ)*r (j+1)*g (n-j))| := abs_sub _ _
            _ ≤ (|-Bnc04b.auxiliaryJetProduct n rU (fun i => f (i+1))| +
                |Bnc04b.auxiliaryJetProduct n (fun i => r (i+1)) g|) +
                |2*(∑ j ∈ Finset.range n, (n.choose (j+1):ℝ)*r (j+1)*g (n-j))| :=
              add_le_add (abs_sub _ _) le_rfl
            _ ≤ _ := by
              rw [abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
              nlinarith [h1',h2',hlow]
        have hcoef : (2:ℝ)^n*C*C*(R+3*(M*B^n)) ≤ M*B^(n+1) := by
          have hR' : R+3*(M*B^n) ≤ (R+3*C)*(M*B^n) := by nlinarith
          calc
            _ ≤ (2:ℝ)^k*C*C*((R+3*C)*(M*B^n)) := by
              gcongr
              norm_num
            _ = ((2:ℝ)^k*C*C*(R+3*C))*(M*B^n) := by ring
            _ ≤ B*(M*B^n) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              dsimp only [B]
              linarith
            _ = M*B^(n+1) := by rw [pow_succ]; ring
        have hbound : (x/C)*|g (n+1)| ≤
            (2:ℝ)^n*C*(R+3*(M*B^n))*t^(n+1) := by
          have hlow' := mul_le_mul_of_nonneg_right hr0 (abs_nonneg (g (n+1)))
          nlinarith [mul_nonneg hrpos.le (abs_nonneg (g (n+1)))]
        have hfinal : x*|g (n+1)| ≤ M*B^(n+1)*t^(n+1) := by
          have hh := mul_le_mul_of_nonneg_left hbound hCp.le
          have hcancel : C*(x/C*|g (n+1)|) = x*|g (n+1)| := by field_simp
          rw [hcancel] at hh
          nlinarith [mul_le_mul_of_nonneg_right hcoef (pow_nonneg ht.le (n+1))]
        calc
          _ ≤ (M*B^(n+1)*t^(n+1))/x := (le_div_iff₀ hx).mpr (by nlinarith)
          _ = _ := by ring
  intro i hi
  exact (hg i hi).trans (by gcongr)

end CriticalCollapse.ExtOwnerD
