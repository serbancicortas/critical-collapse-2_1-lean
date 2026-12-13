module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.RrChainD

/-- STRIP2-J outgoing data (STRIP2-CLOSE section 5.2): insert the
raw background estimates into each of the five checked products.
The positive radius-jet denominator and the complete third-lapse
weight Q, including its T loss, remain explicit. -/
theorem strip2J_boundedDataProducts {A M T D P1 P2 R2 L1 L2 Q
    r rv r2 p p2 l1 l2 : ℝ}
    (hA : 1 ≤ A) (hT : 0 < T) (hD : 0 < D)
    (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hR2 : 0 ≤ R2)
    (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2)
    (hr : |r| ≤ A*T) (hrv : D/A ≤ rv) (hr2 : |r2| ≤ A*R2)
    (hp : |p| ≤ A*P1) (hp2 : |p2| ≤ A*P2)
    (hl1 : |l1| ≤ A*L1) (hl2 : |l2| ≤ A*L2)
    (hProducts : P1^2*L1 ≤ M*Q ∧ T*P1*P2*L1/D ≤ M*Q ∧
      T*P1^2*R2*L1/D^2 ≤ M*Q ∧ T*P1^2*L2/D ≤ M*Q ∧
      T^2*P1^4*L1/D^2 ≤ M*Q) :
    |p^2*l1| ≤ M*A^3*Q ∧
    |r*p*p2*l1/rv| ≤ M*A^5*Q ∧
    |r*p^2*r2*l1/rv^2| ≤ M*A^7*Q ∧
    |r*p^2*l2/rv| ≤ M*A^5*Q ∧
    |r^2*p^4*l1/rv^2| ≤ M*A^9*Q := by
  have hA0 : 0 < A := by linarith only [hA]
  have hrv0 : 0 < rv := (div_pos hD hA0).trans_le hrv
  obtain ⟨H1,H2,H3,H4,H5⟩ := hProducts
  refine ⟨?_,?_,?_,?_,?_⟩
  · calc
      _ = |p|^2*|l1| := by rw [abs_mul,abs_pow]
      _ ≤ (A*P1)^2*(A*L1) := by gcongr
      _ = A^3*(P1^2*L1) := by ring
      _ ≤ A^3*(M*Q) := by gcongr
      _ = _ := by ring
  · calc
      _ = |r| *|p| *|p2| *|l1|/rv := by
        rw [abs_div,abs_mul,abs_mul,abs_mul,abs_of_pos hrv0]
      _ ≤ (A*T)*(A*P1)*(A*P2)*(A*L1)/(D/A) := by gcongr
      _ = A^5*(T*P1*P2*L1/D) := by field_simp
      _ ≤ A^5*(M*Q) := by gcongr
      _ = _ := by ring
  · calc
      _ = |r| *|p|^2*|r2| *|l1|/rv^2 := by
        rw [abs_div,abs_mul,abs_mul,abs_mul,abs_pow,abs_pow,abs_of_pos hrv0]
      _ ≤ (A*T)*(A*P1)^2*(A*R2)*(A*L1)/(D/A)^2 := by gcongr
      _ = A^7*(T*P1^2*R2*L1/D^2) := by field_simp
      _ ≤ A^7*(M*Q) := by gcongr
      _ = _ := by ring
  · calc
      _ = |r| *|p|^2*|l2|/rv := by
        rw [abs_div,abs_mul,abs_mul,abs_pow,abs_of_pos hrv0]
      _ ≤ (A*T)*(A*P1)^2*(A*L2)/(D/A) := by gcongr
      _ = A^5*(T*P1^2*L2/D) := by field_simp
      _ ≤ A^5*(M*Q) := by gcongr
      _ = _ := by ring
  · calc
      _ = |r|^2*|p|^4*|l1|/rv^2 := by
        rw [abs_div,abs_mul,abs_mul,abs_pow,abs_pow,abs_pow,abs_of_pos hrv0]
      _ ≤ (A*T)^2*(A*P1)^4*(A*L1)/(D/A)^2 := by gcongr
      _ = A^9*(T^2*P1^4*L1/D^2) := by field_simp
      _ ≤ A^9*(M*Q) := by gcongr
      _ = _ := by ring

/-- STRIP2-J outgoing lapse assembly (STRIP2-CLOSE section 5.2):
every coefficient and sign in the exact third-lapse datum is retained.
The coefficient 10*B^3*M*A^9 is chosen from standing comparison
constants, before the outgoing cone point is chosen. -/
theorem strip2J_assembleThirdDatum {A B M Q j k r rv r2 p p2 l1 l2 l3 : ℝ}
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hM : 1 ≤ M) (hQ : 0 ≤ Q)
    (hj : |j| ≤ B) (hk : |k| ≤ 1) (hl3 : |l3| ≤ A*Q)
    (hProducts : |p^2*l1| ≤ M*A^3*Q ∧
      |r*p*p2*l1/rv| ≤ M*A^5*Q ∧
      |r*p^2*r2*l1/rv^2| ≤ M*A^7*Q ∧
      |r*p^2*l2/rv| ≤ M*A^5*Q ∧
      |r^2*p^4*l1/rv^2| ≤ M*A^9*Q) :
    |j^3*(l3+k*(p^2*l1+2*r*p*p2*l1/rv-
      r*p^2*r2*l1/rv^2+3*r*p^2*l2/rv)+2*k^2*r^2*p^4*l1/rv^2)| ≤
      10*B^3*M*A^9*Q := by
  have hM0 : 0 ≤ M := by linarith only [hM]
  have hAN : A ≤ M*A^9 := by
    calc
      A = A^1 := (pow_one A).symm
      _ ≤ A^9 := pow_le_pow_right₀ hA (by norm_num)
      _ ≤ M*A^9 := le_mul_of_one_le_left (by positivity) hM
  have liftBound {x b : ℝ} (hb : b ≤ M*A^9) (hx : |x| ≤ b*Q) :
      |x| ≤ M*A^9*Q := hx.trans (mul_le_mul_of_nonneg_right hb hQ)
  have up (i : ℕ) (hi : i ≤ 9) : M*A^i ≤ M*A^9 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA hi) hM0
  obtain ⟨H1,H2,H3,H4,H5⟩ := hProducts
  have q0 := liftBound hAN hl3
  have q1 := liftBound (up 3 (by norm_num)) H1
  have q2 := liftBound (up 5 (by norm_num)) H2
  have q3 := liftBound (up 7 (by norm_num)) H3
  have q4 := liftBound (up 5 (by norm_num)) H4
  have sumBound : |p^2*l1+2*(r*p*p2*l1/rv)-
      r*p^2*r2*l1/rv^2+3*(r*p^2*l2/rv)| ≤ 7*(M*A^9*Q) := by
    calc
      _ ≤ |p^2*l1+2*(r*p*p2*l1/rv)-r*p^2*r2*l1/rv^2|+
          |3*(r*p^2*l2/rv)| := abs_add_le _ _
      _ ≤ |p^2*l1+2*(r*p*p2*l1/rv)|+|r*p^2*r2*l1/rv^2|+
          |3*(r*p^2*l2/rv)| := by gcongr; exact abs_sub _ _
      _ ≤ |p^2*l1|+|2*(r*p*p2*l1/rv)|+|r*p^2*r2*l1/rv^2|+
          |3*(r*p^2*l2/rv)| := by gcongr; exact abs_add_le _ _
      _ = |p^2*l1|+2*|r*p*p2*l1/rv|+|r*p^2*r2*l1/rv^2|+
          3*|r*p^2*l2/rv| := by norm_num [abs_mul]
      _ ≤ _ := by linarith only [q1,q2,q3,q4]
  have total : |l3+k*(p^2*l1+2*(r*p*p2*l1/rv)-
      r*p^2*r2*l1/rv^2+3*(r*p^2*l2/rv))+2*k^2*(r^2*p^4*l1/rv^2)| ≤
      10*M*A^9*Q := by
    calc
      _ ≤ |l3|+|k| *|p^2*l1+2*(r*p*p2*l1/rv)-r*p^2*r2*l1/rv^2+
          3*(r*p^2*l2/rv)|+2*|k|^2*|r^2*p^4*l1/rv^2| := by
        calc
          _ ≤ |l3+k*(p^2*l1+2*(r*p*p2*l1/rv)-r*p^2*r2*l1/rv^2+
              3*(r*p^2*l2/rv))|+|2*k^2*(r^2*p^4*l1/rv^2)| := abs_add_le _ _
          _ ≤ _ := by
            rw [abs_mul,abs_mul,abs_pow]
            norm_num
            have H := abs_add_le l3
              (k*(p^2*l1+2*(r*p*p2*l1/rv)-r*p^2*r2*l1/rv^2+3*(r*p^2*l2/rv)))
            rw [abs_mul] at H
            exact H
      _ ≤ M*A^9*Q+1*(7*(M*A^9*Q))+2*1^2*(M*A^9*Q) := by gcongr
      _ = _ := by ring
  calc
    _ = |j|^3*|l3+k*(p^2*l1+2*(r*p*p2*l1/rv)-
        r*p^2*r2*l1/rv^2+3*(r*p^2*l2/rv))+2*k^2*(r^2*p^4*l1/rv^2)| := by
      rw [abs_mul,abs_pow]
      congr 2
      ring
    _ ≤ B^3*(10*M*A^9*Q) := by gcongr
    _ = _ := by ring

end CriticalCollapse.RrChainD
