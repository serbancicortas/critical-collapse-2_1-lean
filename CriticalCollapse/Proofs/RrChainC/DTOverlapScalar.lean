module

public import CriticalCollapse.Proofs.RrChainC.DTOverlapScalarPowers

@[expose] public section
namespace CriticalCollapse.RrChainC

/-- Graph node STRIP2-DT (source L.1124–1141,L.1167–1173,L.1204,
L.1242): all three power-chart scalar-error jets satisfy the outgoing
strip weights. The full Region I input estimates are instantiated in a
separate source lemma; this numerical result fixes C before cone scales. -/
theorem strip2Dt_overlapScalarBounds {A K a m delta : ℝ}
    (hA : 0 < A) (hK : 0 < K) (ha : 0 ≤ a) (hm : 4 ≤ m)
    (hdelta : 0 ≤ delta) (hindex : 2*m*a = 2*m-1) :
    ∃ C > 0, ∀ T W p1 p2 p3 : ℝ,
      0 < T → T ≤ 1 → 0 < W → W ≤ 1 →
      K*T^(a+2) ≤ W^(2*m) →
      |p1| ≤ A*(T^(a+1)*W^(-2*m*a)+T^delta) →
      |p2| ≤ A*T^(a+1)*W^(-2*m*(a+1)) →
      |p3| ≤ A*T^(a+1)*W^(-2*m*(a+2)) →
      |(2*m*W^(2*m-1))*p1| ≤ C*W^(m-1)*T^(-(1 : ℝ)/2) ∧
      |(2*m*W^(2*m-1))^2*p2-
        (2*m*(2*m-1)*W^(2*m-2))*p1| ≤ C*W^(m-2)*T^(-(1 : ℝ)/2) ∧
      |(2*m*W^(2*m-1))^3*p3-
        3*(2*m*W^(2*m-1))*(2*m*(2*m-1)*W^(2*m-2))*p2+
        (2*m*(2*m-1)*(2*m-2)*W^(2*m-3))*p1| ≤ C*W^(m-3)*T^(-(1 : ℝ)/2) := by
  let d := 2*m
  let M := K^(-(1 : ℝ)/2)+1
  let C1 := A*M*d
  let C2 := A*M*(d^2+d*(d-1))
  let C3 := A*M*(d^3+3*d^2*(d-1)+d*(d-1)*(d-2))
  have hd : 0 < d := by dsimp [d]; linarith only [hm]
  have hd1 : 0 ≤ d-1 := by dsimp [d]; linarith only [hm]
  have hd2 : 0 ≤ d-2 := by dsimp [d]; linarith only [hm]
  have hM : 0 < M := by dsimp [M]; positivity
  have hC1 : 0 < C1 := by dsimp [C1]; positivity
  have hC2 : 0 ≤ C2 := by dsimp [C2]; positivity
  have hC3 : 0 ≤ C3 := by dsimp [C3]; positivity
  refine ⟨C1+C2+C3,by linarith only [hC1,hC2,hC3],?_⟩
  intro T W p1 p2 p3 hT hT1 hW hW1 hcurve hp1 hp2 hp3
  have hp1' : |p1| ≤ A*(T^(a+1)*W^(-d*a)+T^delta) := by simpa only [d,neg_mul] using hp1
  have hp2' : |p2| ≤ A*T^(a+1)*W^(-d*(a+1)) := by simpa only [d,neg_mul] using hp2
  have hp3' : |p3| ≤ A*T^(a+1)*W^(-d*(a+2)) := by simpa only [d,neg_mul] using hp3
  have powers (k : ℝ) := strip2Dt_overlapScalarPowers hT hT1 hW hW1 hK ha
    (by linarith only [hm] : 0 ≤ m) hdelta hcurve k
  have sumBound (k : ℝ) : T^(a+1)*W^(1-k)+T^delta*W^(d-k) ≤
      M*(W^(m-k)*T^(-(1 : ℝ)/2)) := by
    have h := add_le_add (powers k).1 (powers k).2
    dsimp only [d] at *
    convert h using 1
    dsimp only [M]
    ring
  have monoBound (k : ℝ) : T^(a+1)*W^(1-k) ≤ M*(W^(m-k)*T^(-(1 : ℝ)/2)) := by
    calc
      _ ≤ T^(a+1)*W^(1-k)+T^delta*W^(d-k) := le_add_of_nonneg_right (by positivity)
      _ ≤ _ := sumBound k
  have first (k : ℝ) : W^(d-k)*|p1| ≤ A*M*(W^(m-k)*T^(-(1 : ℝ)/2)) := by
    have he : d-k+(-d*a) = 1-k := by dsimp only [d]; nlinarith only [hindex]
    calc
      _ ≤ W^(d-k)*(A*(T^(a+1)*W^(-d*a)+T^delta)) := by gcongr
      _ = A*(T^(a+1)*W^(1-k)+T^delta*W^(d-k)) := by
        rw [← he,Real.rpow_add hW]
        ring
      _ ≤ A*(M*(W^(m-k)*T^(-(1 : ℝ)/2))) := mul_le_mul_of_nonneg_left (sumBound k) hA.le
      _ = _ := by ring
  have higher {p b : ℝ} (hp : |p| ≤ A*T^(a+1)*W^b)
      (e k : ℝ) (he : e+b = 1-k) :
      W^e*|p| ≤ A*M*(W^(m-k)*T^(-(1 : ℝ)/2)) := by
    calc
      _ ≤ W^e*(A*T^(a+1)*W^b) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = A*(T^(a+1)*W^(1-k)) := by rw [← he,Real.rpow_add hW]; ring
      _ ≤ A*(M*(W^(m-k)*T^(-(1 : ℝ)/2))) := mul_le_mul_of_nonneg_left (monoBound k) hA.le
      _ = _ := by ring
  have h2 := higher hp2' (2*(d-1)) 2 (by dsimp only [d]; nlinarith only [hindex])
  have h31 := higher hp3' (3*(d-1)) 3 (by dsimp only [d]; nlinarith only [hindex])
  have h32 := higher hp2' ((d-1)+(d-2)) 3 (by dsimp only [d]; nlinarith only [hindex])
  have point (j : ℕ) (p : ℝ) : |(d*W^(d-1))^j*p| =
      d^j*(W^((d-1)*(j : ℝ))*|p|) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d*W^(d-1))^j),
      mul_pow,← Real.rpow_mul_natCast hW.le]
    ring
  have term (k coeff : ℝ) (hc : 0 ≤ coeff) : |coeff*W^(d-k)*p1| ≤
      coeff*A*M*(W^(m-k)*T^(-(1 : ℝ)/2)) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ coeff*W^(d-k))]
    calc
      _ = coeff*(W^(d-k)*|p1|) := by ring
      _ ≤ coeff*(A*M*(W^(m-k)*T^(-(1 : ℝ)/2))) := mul_le_mul_of_nonneg_left (first k) hc
      _ = _ := by ring
  have b1 : |d*W^(d-1)*p1| ≤ C1*(W^(m-1)*T^(-(1 : ℝ)/2)) := by
    simpa only [C1,mul_comm d A,mul_assoc,mul_left_comm] using term 1 d hd.le
  have b2 : |(d*W^(d-1))^2*p2-(d*(d-1)*W^(d-2))*p1| ≤
      C2*(W^(m-2)*T^(-(1 : ℝ)/2)) := by
    have t2 : |(d*W^(d-1))^2*p2| ≤ d^2*A*M*(W^(m-2)*T^(-(1 : ℝ)/2)) := by
      rw [point]
      norm_num only [Nat.cast_ofNat]
      rw [show (d-1)*(2 : ℝ) = 2*(d-1) by ring]
      have H := mul_le_mul_of_nonneg_left h2 (sq_nonneg d)
      convert H using 1
      ring
    calc
      _ ≤ |(d*W^(d-1))^2*p2|+|(d*(d-1)*W^(d-2))*p1| := abs_sub _ _
      _ ≤ d^2*A*M*(W^(m-2)*T^(-(1 : ℝ)/2))+
          d*(d-1)*A*M*(W^(m-2)*T^(-(1 : ℝ)/2)) := add_le_add t2 (term 2 (d*(d-1)) (by positivity))
      _ = _ := by dsimp [C2]; ring
  have b3 : |(d*W^(d-1))^3*p3-3*(d*W^(d-1))*(d*(d-1)*W^(d-2))*p2+
      (d*(d-1)*(d-2)*W^(d-3))*p1| ≤ C3*(W^(m-3)*T^(-(1 : ℝ)/2)) := by
    have t31 : |(d*W^(d-1))^3*p3| ≤ d^3*A*M*(W^(m-3)*T^(-(1 : ℝ)/2)) := by
      rw [point]
      norm_num only [Nat.cast_ofNat]
      rw [show (d-1)*(3 : ℝ) = 3*(d-1) by ring]
      have H := mul_le_mul_of_nonneg_left h31 (show 0 ≤ d^3 by positivity)
      convert H using 1
      ring
    have t32 : |3*(d*W^(d-1))*(d*(d-1)*W^(d-2))*p2| ≤
        3*d^2*(d-1)*A*M*(W^(m-3)*T^(-(1 : ℝ)/2)) := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 3*(d*W^(d-1))*(d*(d-1)*W^(d-2)))]
      have H := mul_le_mul_of_nonneg_left h32 (show 0 ≤ 3*d^2*(d-1) by positivity)
      convert H using 1
      · rw [Real.rpow_add hW]; ring
      · ring
    calc
      _ ≤ |(d*W^(d-1))^3*p3|+|3*(d*W^(d-1))*(d*(d-1)*W^(d-2))*p2|+
          |(d*(d-1)*(d-2)*W^(d-3))*p1| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ d^3*A*M*(W^(m-3)*T^(-(1 : ℝ)/2))+
          3*d^2*(d-1)*A*M*(W^(m-3)*T^(-(1 : ℝ)/2))+
          d*(d-1)*(d-2)*A*M*(W^(m-3)*T^(-(1 : ℝ)/2)) :=
        add_le_add (add_le_add t31 t32) (term 3 (d*(d-1)*(d-2)) (by positivity))
      _ = _ := by dsimp [C3]; ring
  have lift {x c e : ℝ} (hx : x ≤ c*(W^e*T^(-(1 : ℝ)/2))) (hc : c ≤ C1+C2+C3) :
      x ≤ (C1+C2+C3)*W^e*T^(-(1 : ℝ)/2) := by
    calc
      _ ≤ c*(W^e*T^(-(1 : ℝ)/2)) := hx
      _ ≤ (C1+C2+C3)*(W^e*T^(-(1 : ℝ)/2)) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by ring
  exact ⟨lift b1 (by linarith only [hC2,hC3]),lift b2 (by linarith only [hC1,hC3]),
    lift b3 (by linarith only [hC1,hC2])⟩

end CriticalCollapse.RrChainC
