module

public import CriticalCollapse.Proofs.RiiEps.SecondLapseKernel

@[expose] public section

namespace CriticalCollapse.RiiEps

/-- Graph node STRIP2-G, G4 (STRIP2-CLOSE §§4.2, 4.5): the strip width
controls the differentiated scalar-wave products by the two mixed scalar
weights in the G4 kernel. The comparisons include the zero seam. -/
theorem third_scalar_mixed_weights {U t a n K : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : 0 ≤ a) (hn : 4 ≤ n) (hK : 1 ≤ K)
    (hw : t^n ≤ K*U^((a+2)/2)) :
    let D := U^(a+2)+t^(2*n-1)
    let R2 := U^(2*a+3)+U^(a+2)*t^(n-1-n/(a+2))+t^(2*n-2)
    let P1 := U^(a+1)+t^(n-1)*U^(-(1/2):ℝ)
    let P2 := U^(2*a+2)+t^(n-2)*U^(-(1/2):ℝ)
    let F1 := U^a+t^(n-1)*U^(-(3/2):ℝ)
    let F2 := U^(2*a+1)+t^(n-2)*U^(-(3/2):ℝ)
    P1*U^(-(1:ℝ)) = F1 ∧ P2*U^(-(1:ℝ)) = F2 ∧
    D*U^(-(2:ℝ)) ≤ K*F1 ∧ R2*U^(-(2:ℝ)) ≤ (1+2*K)*F2 ∧
    U^(a+1)*P1*U^(-(1:ℝ)) ≤ F2 ∧
    D*F1*U^(-(1:ℝ)) ≤ (1+2*K)*F2 := by
  intro D R2 P1 P2 F1 F2
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hu (x y : ℝ) : U^x*U^y = U^(x+y) := (Real.rpow_add hU x y).symm
  have hmon (x y z : ℝ) (h : z ≤ x+y) : U^x*U^y ≤ U^z :=
    (hu x y).le.trans (Real.rpow_le_rpow_of_exponent_ge hU hU1 h)
  have htmono (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : t^y ≤ t^x := by
    rcases ht.eq_or_lt with he | hpos
    · rw [← he, Real.zero_rpow hx.ne', Real.zero_rpow (hx.trans_le hxy).ne']
    · exact Real.rpow_le_rpow_of_exponent_ge hpos ht1 hxy
  have hsplit (j : ℝ) (hj : j < n) :
      t^(2*n-j) ≤ K*U^((a+2)/2)*t^(n-j) := by
    have he : t^(2*n-j) = t^n*t^(n-j) := by
      rw [← Real.rpow_add_of_nonneg ht (show 0 ≤ n by linarith) (show 0 ≤ n-j by linarith)]
      congr 1
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_right hw (by positivity)
  have h1 : P1*U^(-(1:ℝ)) = F1 := by
    dsimp only [P1,F1]
    rw [add_mul, hu, mul_assoc, hu]
    ring_nf
  have h2 : P2*U^(-(1:ℝ)) = F2 := by
    dsimp only [P2,F2]
    rw [add_mul, hu, mul_assoc, hu]
    ring_nf
  have hD2 : D*U^(-(2:ℝ)) ≤ K*F1 := by
    dsimp only [D,F1]
    rw [add_mul, hu, show a+2+(-2)=a by ring, mul_add]
    apply add_le_add (le_mul_of_one_le_left (by positivity) hK)
    calc
      _ ≤ K*U^((a+2)/2)*t^(n-1)*U^(-(2:ℝ)) :=
        mul_le_mul_of_nonneg_right (hsplit 1 (by linarith)) (by positivity)
      _ = (K*t^(n-1))*(U^((a+2)/2)*U^(-(2:ℝ))) := by ring
      _ ≤ (K*t^(n-1))*U^(-(3/2):ℝ) := by gcongr; exact hmon _ _ _ (by linarith)
      _ = _ := by ring
  have hmixPower : U^a*t^(n-1-n/(a+2)) ≤ F2 := by
    let d := n/(a+2)
    have hd : 2*d ≤ n := by
      dsimp only [d]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by linarith : 0 < a+2)).mpr
      nlinarith only [mul_nonneg ha (show 0 ≤ n by linarith)]
    have hpure : U^a*U^(a+1) = U^(2*a+1) := by rw [hu]; congr 1; ring
    by_cases hsmall : t^(n-1-d) ≤ U^(a+1)
    · change U^a*t^(n-1-d) ≤ F2
      exact (mul_le_mul_of_nonneg_left hsmall (by positivity)).trans
        (hpure.le.trans (le_add_of_nonneg_right (by positivity)))
    · have ht0 : 0 < t := by
        rcases ht.eq_or_lt with he | h
        · exact False.elim (hsmall (by rw [← he,Real.zero_rpow (by linarith)]; positivity))
        · exact h
      have hlarge : U^(a+1) ≤ t^(d-1) :=
        (le_of_not_ge hsmall).trans
          (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith))
      have hcancel : U^a*U^(-(a+1)) = U^(-(1:ℝ)) := by rw [hu]; congr 1; ring
      have htadd : t^(n-1-d)*t^(d-1) = t^(n-2) := by
        rw [← Real.rpow_add ht0]; congr 1; ring
      change U^a*t^(n-1-d) ≤ F2
      calc
        _ = (U^(a+1)*U^(-(a+1)))*(U^a*t^(n-1-d)) := by
          rw [hu,add_neg_cancel,Real.rpow_zero,one_mul]
        _ ≤ (t^(d-1)*U^(-(a+1)))*(U^a*t^(n-1-d)) := by gcongr
        _ = t^(n-2)*U^(-(1:ℝ)) := by
          rw [← htadd, ← hcancel]; ring
        _ ≤ t^(n-2)*U^(-(3/2):ℝ) := by
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by norm_num)) (by positivity)
        _ ≤ F2 := le_add_of_nonneg_left (by positivity)
  have hR2 : R2*U^(-(2:ℝ)) ≤ (1+2*K)*F2 := by
    dsimp only [R2,F2]
    have hpure : U^(2*a+3)*U^(-(2:ℝ)) = U^(2*a+1) := by rw [hu]; congr 1; ring
    have hmix : U^(a+2)*t^(n-1-n/(a+2))*U^(-(2:ℝ)) ≤ F2 := by
      calc
        _ = U^a*t^(n-1-n/(a+2)) := by
          rw [mul_right_comm,hu,show a+2+(-2)=a by ring]
        _ ≤ _ := hmixPower
    have htail : t^(2*n-2)*U^(-(2:ℝ)) ≤ K*(t^(n-2)*U^(-(3/2):ℝ)) := by
      calc
        _ ≤ K*U^((a+2)/2)*t^(n-2)*U^(-(2:ℝ)) :=
          mul_le_mul_of_nonneg_right (hsplit 2 (by linarith)) (by positivity)
        _ = (K*t^(n-2))*(U^((a+2)/2)*U^(-(2:ℝ))) := by ring
        _ ≤ (K*t^(n-2))*U^(-(3/2):ℝ) := by gcongr; exact hmon _ _ _ (by linarith)
        _ = _ := by ring
    rw [add_mul, add_mul, hpure]
    nlinarith only [hmix,htail, mul_nonneg (show 0 ≤ 2*K-1 by linarith)
      (Real.rpow_nonneg hU.le (2*a+1)), mul_nonneg hK0
      (show 0 ≤ t^(n-2)*U^(-(3/2):ℝ) by positivity)]
  have hPF : U^(a+1)*F1 ≤ F2 := by
    dsimp only [F1,F2]
    rw [mul_add, hu, show a+1+a=2*a+1 by ring, ← mul_left_comm]
    apply add_le_add_right
    apply mul_le_mul (htmono _ _ (by linarith) (by linarith))
      (hmon _ _ _ (by linarith)) (by positivity) (by positivity)
  have hDF : D*F1*U^(-(1:ℝ)) ≤ (1+2*K)*F2 := by
    have htail : t^(2*n-1)*U^(-(1:ℝ)) ≤ K*t^(n-1) := by
      calc
        _ ≤ K*U^((a+2)/2)*t^(n-1)*U^(-(1:ℝ)) :=
          mul_le_mul_of_nonneg_right (hsplit 1 (by linarith)) (by positivity)
        _ = (K*t^(n-1))*(U^((a+2)/2)*U^(-(1:ℝ))) := by ring
        _ ≤ (K*t^(n-1))*U^(0:ℝ) := by gcongr; exact hmon _ _ _ (by linarith)
        _ = _ := by rw [Real.rpow_zero,mul_one]
    have htF : t^(n-1)*F1 ≤ 2*F2 := by
      have hx : t^(n-1) ≤ t^(n-2) := htmono _ _ (by linarith) (by linarith)
      have hx1 : t^(n-1) ≤ 1 := Real.rpow_le_one ht ht1 (by linarith)
      have hu' : U^a ≤ U^(-(3/2):ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)
      dsimp only [F1,F2]
      rw [mul_add]
      have hfirst := mul_le_mul hx hu' (by positivity) (by positivity : 0 ≤ t^(n-2))
      have hsecond := mul_le_mul hx1 (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ U^(-(3/2):ℝ)))
        (by positivity : 0 ≤ t^(n-1)*U^(-(3/2):ℝ)) zero_le_one
      nlinarith only [hfirst,hsecond,Real.rpow_nonneg hU.le (2*a+1)]
    calc
      _ = U^(a+1)*F1 + (t^(2*n-1)*U^(-(1:ℝ)))*F1 := by
        dsimp only [D]
        rw [mul_right_comm,add_mul,hu,show a+2+(-1)=a+1 by ring,add_mul]
      _ ≤ F2+(K*t^(n-1))*F1 :=
        add_le_add hPF (mul_le_mul_of_nonneg_right htail (by dsimp [F1]; positivity))
      _ ≤ F2+K*(2*F2) := by rw [mul_assoc]; gcongr
      _ = _ := by ring
  exact ⟨h1,h2,hD2,hR2,by rw [mul_assoc,h1]; exact hPF,hDF⟩

end CriticalCollapse.RiiEps
