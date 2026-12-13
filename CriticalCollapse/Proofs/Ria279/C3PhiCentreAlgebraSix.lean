module

public import CriticalCollapse.Proofs.Ria279.C3PhiWeightedThirdFive

@[expose] public section
namespace CriticalCollapse.Ria279

/-- Graph node P:main-proposition-region-i#c3-phi-estimates,
weighted centre criterion (arXiv v1 L.1177–1181,L1204): a vanishing 3-jet
makes the third weighted derivative O(r^(3/2)). -/
theorem ribC3phi_weightedThird_bound6 {S A B f f1 f2 f3 rv rvv rvvv w3 : ℝ}
    (hS : 0 < S) (hA : 0 ≤ A) (hB : 0 ≤ B) (hSB : S^2 ≤ B)
    (hf : |f| ≤ A*S^8) (hf1 : |f1| ≤ A*S^6)
    (hf2 : |f2| ≤ A*S^4) (hf3 : |f3| ≤ A*S^2)
    (hrv : |rv| ≤ B) (hrvv : |rvv| ≤ B) (hrvvv : |rvvv| ≤ B)
    (he : w3 = S*f3+(3*rv/(2*S))*f2+
      3*(rvv/(2*S)-rv^2/(4*S^3))*f1+
      f*(rvvv/(2*S)-3*rv*rvv/(4*S^3)+3*rv^3/(8*S^5))) :
    |w3| ≤ (A*(1+2*B+3*B^2+3*B^3))*S^3 := by
  have b1 : |S*f3| ≤ A*S^3 := by
    rw [abs_mul,abs_of_pos hS]
    calc
      _ ≤ S*(A*S^2) := by gcongr
      _ = _ := by ring
  have b2 : |rv*f2/S| ≤ (A*B)*S^3 := by
    rw [abs_div,abs_mul,abs_of_pos hS]
    calc
      _ ≤ B*(A*S^4)/S := by gcongr
      _ = _ := by field_simp
  have b3 : |rvv*f1/S| ≤ (A*B^2)*S^3 := by
    rw [abs_div,abs_mul,abs_of_pos hS]
    calc
      _ ≤ B*(A*S^6)/S := by gcongr
      _ = (A*B*S^3)*S^2 := by field_simp
      _ ≤ (A*B*S^3)*B := by gcongr
      _ = _ := by ring
  have b4 : |rv^2*f1/S^3| ≤ (A*B^2)*S^3 := by
    rw [abs_div,abs_mul,abs_pow,abs_pow,abs_of_pos hS]
    calc
      _ ≤ B^2*(A*S^6)/S^3 := by gcongr
      _ = _ := by field_simp
  have b5 : |f*rvvv/S| ≤ (A*B^3)*S^3 := by
    rw [abs_div,abs_mul,abs_of_pos hS]
    calc
      _ ≤ (A*S^8)*B/S := by gcongr
      _ = (A*B*S^3)*(S^2)^2 := by field_simp
      _ ≤ (A*B*S^3)*B^2 := by gcongr
      _ = _ := by ring
  have b6 : |f*rv*rvv/S^3| ≤ (A*B^3)*S^3 := by
    rw [abs_div,abs_mul,abs_mul,abs_pow,abs_of_pos hS]
    calc
      _ ≤ (A*S^8)*B*B/S^3 := by gcongr
      _ = (A*B^2*S^3)*S^2 := by field_simp
      _ ≤ (A*B^2*S^3)*B := by gcongr
      _ = _ := by ring
  have b7 : |f*rv^3/S^5| ≤ (A*B^3)*S^3 := by
    rw [abs_div,abs_mul,abs_pow,abs_pow,abs_of_pos hS]
    calc
      _ ≤ (A*S^8)*B^3/S^5 := by gcongr
      _ = _ := by field_simp
  have ee : w3 = S*f3+(3/2)*(rv*f2/S)+(3/2)*(rvv*f1/S)-
      (3/4)*(rv^2*f1/S^3)+(1/2)*(f*rvvv/S)-
      (3/4)*(f*rv*rvv/S^3)+(3/8)*(f*rv^3/S^5) := by rw [he]; ring
  have e1 := abs_add_le (S*f3+(3/2)*(rv*f2/S)+(3/2)*(rvv*f1/S)-(3/4)*(rv^2*f1/S^3)+(1/2)*(f*rvvv/S)-(3/4)*(f*rv*rvv/S^3)) ((3/8)*(f*rv^3/S^5))
  have e2 := abs_sub (S*f3+(3/2)*(rv*f2/S)+(3/2)*(rvv*f1/S)-(3/4)*(rv^2*f1/S^3)+(1/2)*(f*rvvv/S)) ((3/4)*(f*rv*rvv/S^3))
  have e3 := abs_add_le (S*f3+(3/2)*(rv*f2/S)+(3/2)*(rvv*f1/S)-(3/4)*(rv^2*f1/S^3)) ((1/2)*(f*rvvv/S))
  have e4 := abs_sub (S*f3+(3/2)*(rv*f2/S)+(3/2)*(rvv*f1/S)) ((3/4)*(rv^2*f1/S^3))
  have e5 := abs_add_le (S*f3+(3/2)*(rv*f2/S)) ((3/2)*(rvv*f1/S))
  have e6 := abs_add_le (S*f3) ((3/2)*(rv*f2/S))
  rw [← ee] at e1
  norm_num only [abs_mul,abs_div] at e1 e2 e3 e4 e5 e6 b1 b2 b3 b4 b5 b6 b7
  have hn1 : 0 ≤ A*B*S^3 := by positivity
  have hn2 : 0 ≤ A*B^2*S^3 := by positivity
  have hn3 : 0 ≤ A*B^3*S^3 := by positivity
  linarith only [e1,e2,e3,e4,e5,e6,b1,b2,b3,b4,b5,b6,b7,hn1,hn2,hn3]

end CriticalCollapse.Ria279
