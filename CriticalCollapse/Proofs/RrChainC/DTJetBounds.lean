module

public import CriticalCollapse.Proofs.RrChainC.DTMonomials

@[expose] public section
namespace CriticalCollapse.RrChainC

private theorem pairBound {x y k N Q : ℝ}
    (hx : |x| ≤ N*Q) (hy : |y| ≤ N*Q) (hk : |k| ≤ 1) :
    |x+k*y| ≤ 2*N*Q := by
  calc
    |x+k*y| ≤ |x|+|k| * |y| := by simpa only [abs_mul] using abs_add_le x (k*y)
    _ ≤ N*Q+1*(N*Q) := by gcongr
    _ = _ := by ring

private theorem radiusBound {x y z t q k N Q : ℝ}
    (hx : |x| ≤ N*Q) (hy : |y| ≤ N*Q) (hz : |z| ≤ N*Q)
    (ht : |t| ≤ N*Q) (hq : |q| ≤ N*Q) (hk : |k| ≤ 1) :
    |x+k*(y+2*z+2*t)+2*k^2*q| ≤ 8*N*Q := by
  have hs : |y+2*z+2*t| ≤ |y|+2*|z|+2*|t| := by
    calc
      _ ≤ |y+2*z|+|2*t| := abs_add_le _ _
      _ ≤ |y|+|2*z|+|2*t| := by gcongr; exact abs_add_le _ _
      _ = _ := by norm_num [abs_mul]
  calc
    _ ≤ |x+k*(y+2*z+2*t)|+|2*k^2*q| := abs_add_le _ _
    _ ≤ |x|+|k*(y+2*z+2*t)|+|2*k^2*q| := by gcongr; exact abs_add_le _ _
    _ = |x|+|k| * |y+2*z+2*t|+2*|k|^2*|q| := by
      norm_num [abs_mul,abs_pow]
    _ ≤ N*Q+1*(N*Q+2*(N*Q)+2*(N*Q))+2*1^2*(N*Q) := by
      gcongr
      exact hs.trans (by gcongr)
    _ = _ := by ring

private theorem scalarBound {x y z t q k N Q : ℝ}
    (hx : |x| ≤ N*Q) (hy : |y| ≤ N*Q) (hz : |z| ≤ N*Q)
    (ht : |t| ≤ N*Q) (hq : |q| ≤ N*Q) (hk : |k| ≤ 1) :
    |x+k*(y+5*z-t)+2*k^2*q| ≤ 10*N*Q := by
  have hs : |y+5*z-t| ≤ |y|+5*|z|+|t| := by
    calc
      _ ≤ |y+5*z|+|t| := abs_sub _ _
      _ ≤ |y|+|5*z|+|t| := by gcongr; exact abs_add_le _ _
      _ = _ := by norm_num [abs_mul]
  calc
    _ ≤ |x+k*(y+5*z-t)|+|2*k^2*q| := abs_add_le _ _
    _ ≤ |x|+|k*(y+5*z-t)|+|2*k^2*q| := by gcongr; exact abs_add_le _ _
    _ = |x|+|k| * |y+5*z-t|+2*|k|^2*|q| := by
      norm_num [abs_mul,abs_pow]
    _ ≤ N*Q+1*(N*Q+5*(N*Q)+N*Q)+2*1^2*(N*Q) := by
      gcongr
      exact hs.trans (by gcongr)
    _ = _ := by ring

/-- Graph node STRIP2-DT (STRIP2-CLOSE §§3.2–3.3, §4.4): the full
eight-jet numerical assembly from all ten checked products and the second
lapse product. This analytic helper keeps the positive radius derivative
denominator and every coefficient of the exact data identities. -/
theorem strip2Dt_assembleJetBounds
    {A M B T D P1 P2 P3 R2 R3 L1 L2 r rv r2 r3 p p2 p3 l1 l2 k j e : ℝ}
    (hA : 1 ≤ A) (hM : 1 ≤ M) (hB : 1 ≤ B)
    (hT : 0 < T) (hD : 0 < D)
    (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hP3 : 0 ≤ P3)
    (hR2 : 0 ≤ R2) (hR3 : 0 ≤ R3) (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2)
    (hr : |r| ≤ A*T) (hrv0 : D/A ≤ rv) (hrv1 : rv ≤ A*D)
    (hr2 : |r2| ≤ A*R2) (hr3 : |r3| ≤ A*R3)
    (hp : |p| ≤ A*P1) (hp2 : |p2| ≤ A*P2) (hp3 : |p3| ≤ A*P3)
    (hl1 : |l1| ≤ A*L1) (hl2 : |l2| ≤ A*L2)
    (hk : |k| ≤ 1) (hj : |j| ≤ B) (he : |e| ≤ 1)
    (hProducts :
      T*P1^2 ≤ M*R2 ∧ T*P1^3/D ≤ M*P2 ∧ D*P1^2 ≤ M*R3 ∧
      T*P1*P2 ≤ M*R3 ∧ T*P1^2*R2/D ≤ M*R3 ∧ T^2*P1^4/D ≤ M*R3 ∧
      P1^3 ≤ M*P3 ∧ T*P1^2*P2/D ≤ M*P3 ∧ T*P1^3*R2/D^2 ≤ M*P3 ∧
      T^2*P1^5/D^2 ≤ M*P3 ∧ T*P1^2*L1/D ≤ M*L2) :
    let C := 10*B^3*M*A^9
    |j*rv| ≤ C*D ∧
    |j^2*(r2+k*r*p^2)| ≤ C*R2 ∧
    |j^3*(r3+k*(rv*p^2+2*r*p*p2+2*r*p^2*r2/rv)+2*k^2*r^2*p^4/rv)| ≤ C*R3 ∧
    |e*j*p| ≤ C*P1 ∧
    |e*j^2*(p2+k*r*p^3/rv)| ≤ C*P2 ∧
    |e*j^3*(p3+k*(p^3+5*r*p^2*p2/rv-r*p^3*r2/rv^2)+2*k^2*r^2*p^5/rv^2)| ≤ C*P3 ∧
    |j*l1| ≤ C*L1 ∧
    |j^2*(l2+k*(r*p^2/rv)*l1)| ≤ C*L2 := by
  have hA0 : 0 < A := by linarith only [hA]
  have hM0 : 0 ≤ M := by linarith only [hM]
  have hB0 : 0 ≤ B := by linarith only [hB]
  have hrv : 0 < rv := (div_pos hD hA0).trans_le hrv0
  let N := M*A^9
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hAN : A ≤ N := by
    calc
      A = A^1 := (pow_one A).symm
      _ ≤ A^9 := pow_le_pow_right₀ hA (by norm_num)
      _ ≤ M*A^9 := le_mul_of_one_le_left (by positivity) hM
  have hN3 : M*A^3 ≤ N := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hA (by norm_num : 3 ≤ (9 : ℕ))) hM0
  have hN5 : M*A^5 ≤ N := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hA (by norm_num : 5 ≤ (9 : ℕ))) hM0
  have hN7 : M*A^7 ≤ N := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hA (by norm_num : 7 ≤ (9 : ℕ))) hM0
  obtain ⟨q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11⟩ :=
    strip2Dt_boundedDataMonomials hA hT hD hP1 hP2 hR2 hL1
      hr hrv0 hrv1 hr2 hp hp2 hl1 hProducts
  have liftBound {x Q b : ℝ} (hb : b ≤ N) (hQ : 0 ≤ Q) (hx : |x| ≤ b*Q) :
      |x| ≤ N*Q := hx.trans (mul_le_mul_of_nonneg_right hb hQ)
  have rsecond := pairBound (liftBound hAN hR2 hr2)
    (liftBound hN3 hR2 q1) hk
  have rthird := radiusBound (liftBound hAN hR3 hr3)
    (liftBound hN3 hR3 q3) (liftBound hN3 hR3 q4)
    (liftBound hN5 hR3 q5) (liftBound hN7 hR3 q6) hk
  have psecond := pairBound (liftBound hAN hP2 hp2)
    (liftBound hN5 hP2 q2) hk
  have pthird := scalarBound (liftBound hAN hP3 hp3)
    (liftBound hN3 hP3 q7) (liftBound hN5 hP3 q8)
    (liftBound hN7 hP3 q9) q10 hk
  have lsecond := pairBound (liftBound hAN hL2 hl2)
    (liftBound hN5 hL2 q11) hk
  have hj1 : |j| ≤ B^3 := hj.trans
    (by simpa only [pow_one] using pow_le_pow_right₀ hB (by norm_num : 1 ≤ (3 : ℕ)))
  have hj2 : |j|^2 ≤ B^3 := (pow_le_pow_left₀ (abs_nonneg j) hj 2).trans
    (pow_le_pow_right₀ hB (by norm_num))
  have hj3 : |j|^3 ≤ B^3 := pow_le_pow_left₀ (abs_nonneg j) hj 3
  have scale {x Q : ℝ} (hQ : 0 ≤ Q) (hx : |x| ≤ 10*N*Q)
      {b : ℝ} (hb : |b| ≤ B^3) : |b*x| ≤ 10*B^3*M*A^9*Q := by
    calc
      _ = |b| * |x| := abs_mul _ _
      _ ≤ B^3*(10*N*Q) := by gcongr
      _ = _ := by dsimp [N]; ring
  have enlarge {x Q t : ℝ} (hQ : 0 ≤ Q) (ht : t ≤ 10) (hx : |x| ≤ t*N*Q) :
      |x| ≤ 10*N*Q := hx.trans (by gcongr)
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have hrva : |rv| ≤ A*D := by simpa only [abs_of_pos hrv] using hrv1
    have hrvN : |rv| ≤ 1*N*D := by simpa only [one_mul] using liftBound hAN hD.le hrva
    exact scale hD.le (enlarge hD.le (by norm_num : (1 : ℝ) ≤ 10) hrvN) hj1
  · convert scale (b := j^2) hR2 (enlarge hR2 (by norm_num) rsecond)
      (by simpa only [abs_pow] using hj2) using 1; congr 1; ring
  · convert scale (b := j^3) hR3 (enlarge hR3 (by norm_num) rthird)
      (by simpa only [abs_pow] using hj3) using 1; congr 1; ring
  · exact scale hP1 (enlarge hP1 (by norm_num : (1 : ℝ) ≤ 10) (by simpa only [one_mul] using (liftBound hAN hP1 hp)))
      (by rw [abs_mul]; exact (mul_le_mul he hj1 (abs_nonneg j) (by norm_num)).trans_eq (one_mul _))
  · convert scale (b := e*j^2) hP2 (enlarge hP2 (by norm_num) psecond)
      (by rw [abs_mul,abs_pow]; exact (mul_le_mul he hj2 (by positivity) (by norm_num)).trans_eq (one_mul _))
      using 1; congr 1; ring
  · convert scale (b := e*j^3) hP3 pthird
      (by rw [abs_mul,abs_pow]; exact (mul_le_mul he hj3 (by positivity) (by norm_num)).trans_eq (one_mul _))
      using 1; congr 1; ring
  · exact scale hL1 (enlarge hL1 (by norm_num : (1 : ℝ) ≤ 10) (by simpa only [one_mul] using (liftBound hAN hL1 hl1))) hj1
  · convert scale (b := j^2) hL2 (enlarge hL2 (by norm_num) lsecond)
      (by simpa only [abs_pow] using hj2) using 1; congr 1; ring

end CriticalCollapse.RrChainC
