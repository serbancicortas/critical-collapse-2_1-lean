module

public import CriticalCollapse.Proofs.RrChainD.GOverlapLapsePowers

@[expose] public section
namespace CriticalCollapse.RrChainD

/-- STRIP2-CLOSE §3.1, Region I logarithmic lapse error. The
first, second and third power-chart jets satisfy the outgoing
weights after the Garfinkle term has been removed. -/
theorem strip2G_overlapLapseError {T W K a m d C L x y z : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1) (hW : 0 < W) (hW1 : W ≤ 1)
    (hK : 0 < K) (ha : 0 ≤ a) (hm : 4 ≤ m) (hd : 0 ≤ d)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hcurve : K*T^(a+2) ≤ W^(2*m))
    (hx : |x| ≤ C*T^(d+1/2)*W^(-m))
    (hy : |y| ≤ C*T^(a+1)*W^(1-4*m)+L)
    (hz : |z| ≤ C*T^(a+1)*W^(1-6*m)) :
    let J := 2*m*W^(2*m-1)
    let J1 := 2*m*(2*m-1)*W^(2*m-2)
    let J2 := 2*m*(2*m-1)*(2*m-2)*W^(2*m-3)
    let B := (1+2*m)^3*(C+L+C*K^(-(1 : ℝ)/2))
    |J*x| ≤ B*(W^(m-1)*T^(-(1 : ℝ)/2)) ∧
    |J^2*y-J1*x| ≤ 2*B*(W^(m-2)*T^(-(1 : ℝ)/2)) ∧
    |J^3*z-3*J*J1*y+J2*x| ≤ 5*B*(W^(m-3)*T^(-(1 : ℝ)/2)) := by
  intro J J1 J2 B
  let N := 2*m
  let M := (1+N)^3
  let P := fun j : ℝ => W^(m-j)*T^(-(1 : ℝ)/2)
  have hN : 8 ≤ N := by dsimp [N]; linarith
  have hM1 : N ≤ M := by dsimp [M]; nlinarith [sq_nonneg N, mul_nonneg (by linarith : 0 ≤ N) (sq_nonneg N)]
  have hM2 : N^2 ≤ M := by dsimp [M]; nlinarith [sq_nonneg N, mul_nonneg (by linarith : 0 ≤ N) (sq_nonneg N)]
  have hM3 : N^3 ≤ M := by dsimp [M]; nlinarith [sq_nonneg N]
  have hKN : 0 ≤ K^(-(1 : ℝ)/2) := by positivity
  have powerProduct (k j : ℝ) : W^(k-j)*W^(1-k) = W^(-j)*W := by
    calc
      _ = W^(-j)*W^(1 : ℝ) := by
        rw [← Real.rpow_add hW,← Real.rpow_add hW,show k-j+(1-k) = -j+1 by ring]
      _ = _ := by rw [Real.rpow_one]
  have first (j b : ℝ) (hb : 0 ≤ b) (hbM : b ≤ M) :
      b*W^(2*m-j)*|x| ≤ B*P j := by
    have H := (strip2G_overlapLapsePowers hT hT1 hW hW1 hK ha
      (by linarith : 0 ≤ m) hd hcurve j).1
    calc
      _ ≤ b*W^(2*m-j)*(C*T^(d+1/2)*W^(-m)) := by gcongr
      _ = b*C*(T^(d+1/2)*W^(m-j)) := by
        rw [show m-j=(2*m-j)+(-m) by ring,Real.rpow_add hW]
        ring
      _ ≤ b*C*P j := mul_le_mul_of_nonneg_left H (by positivity)
      _ ≤ B*P j := by
        dsimp only [B]
        change b*C*P j ≤ M*(C+L+C*K^(-(1 : ℝ)/2))*P j
        gcongr
        linarith [mul_nonneg hC hKN]
  have second (j b : ℝ) (hb : 0 ≤ b) (hbM : b ≤ M) :
      b*W^(4*m-j)*|y| ≤ B*P j := by
    obtain ⟨_,H1,H2⟩ := strip2G_overlapLapsePowers hT hT1 hW hW1 hK ha
      (by linarith : 0 ≤ m) hd hcurve j
    calc
      _ ≤ b*W^(4*m-j)*(C*T^(a+1)*W^(1-4*m)+L) := by gcongr
      _ = b*(C*(T^(a+1)*W^(-j)*W)+L*W^(4*m-j)) := by
        linear_combination b*C*T^(a+1)*powerProduct (4*m) j
      _ ≤ b*(C*(T^(a+1)*W^(-j))+L*W^(4*m-j)) := by
        have h := mul_le_of_le_one_right (show 0 ≤ T^(a+1)*W^(-j) by positivity) hW1
        exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h hC) le_rfl) hb
      _ ≤ b*(C*(K^(-(1 : ℝ)/2)*P j)+L*P j) := by gcongr
      _ ≤ B*P j := by
        calc
          _ = b*(C*K^(-(1 : ℝ)/2)+L)*P j := by ring
          _ ≤ _ := by
            change b*(C*K^(-(1 : ℝ)/2)+L)*P j ≤
              M*(C+L+C*K^(-(1 : ℝ)/2))*P j
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hbM (by linarith) (by positivity) (hb.trans hbM)) (by dsimp [P]; positivity)
  have third (j b : ℝ) (hb : 0 ≤ b) (hbM : b ≤ M) :
      b*W^(6*m-j)*|z| ≤ B*P j := by
    have H := (strip2G_overlapLapsePowers hT hT1 hW hW1 hK ha
      (by linarith : 0 ≤ m) hd hcurve j).2.1
    calc
      _ ≤ b*W^(6*m-j)*(C*T^(a+1)*W^(1-6*m)) := by gcongr
      _ = b*C*(T^(a+1)*W^(-j)*W) := by
        linear_combination b*C*T^(a+1)*powerProduct (6*m) j
      _ ≤ b*C*(T^(a+1)*W^(-j)) := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (by positivity) hW1) (mul_nonneg hb hC)
      _ ≤ b*C*(K^(-(1 : ℝ)/2)*P j) := mul_le_mul_of_nonneg_left H (by positivity)
      _ ≤ B*P j := by
        calc
          _ = b*(C*K^(-(1 : ℝ)/2))*P j := by ring
          _ ≤ _ := by
            change b*(C*K^(-(1 : ℝ)/2))*P j ≤ M*(C+L+C*K^(-(1 : ℝ)/2))*P j
            gcongr
            linarith
  have hz1 : 0 ≤ N-1 := by linarith
  have hz2 : 0 ≤ N-2 := by linarith
  have hNN1 : N*(N-1) ≤ M := (show N*(N-1) ≤ N^2 by nlinarith).trans hM2
  have hNN2 : N*(N-1)*(N-2) ≤ M := by
    calc
      _ ≤ (N*N)*N := by gcongr <;> linarith
      _ = N^3 := by ring
      _ ≤ M := hM3
  have hNN3 : N*(N*(N-1)) ≤ M := by
    calc
      _ ≤ N*(N*N) := by gcongr; linarith
      _ = N^3 := by ring
      _ ≤ M := hM3
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hJ1 : 0 ≤ J1 := by dsimp only [J1]; change 0 ≤ N*(N-1)*_; positivity
  have hJ2 : 0 ≤ J2 := by dsimp only [J2]; change 0 ≤ N*(N-1)*(N-2)*_; positivity
  have hW2 : (W^(2*m-1))^2 = W^(4*m-2) := by
    rw [← Real.rpow_mul_natCast hW.le]
    congr 1
    norm_num
    ring
  have hW3 : (W^(2*m-1))^3 = W^(6*m-3) := by
    rw [← Real.rpow_mul_natCast hW.le]
    congr 1
    norm_num
    ring
  have hx1 : |J*x| ≤ B*P 1 := by
    rw [abs_mul,abs_of_nonneg hJ]
    exact first 1 N (by linarith) hM1
  have hx2 : |J1*x| ≤ B*P 2 := by
    rw [abs_mul,abs_of_nonneg hJ1]
    exact first 2 (N*(N-1)) (by positivity) hNN1
  have hx3 : |J2*x| ≤ B*P 3 := by
    rw [abs_mul,abs_of_nonneg hJ2]
    exact first 3 (N*(N-1)*(N-2)) (by positivity) hNN2
  have hy2 : |J^2*y| ≤ B*P 2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg J)]
    dsimp only [J]
    rw [mul_pow,hW2]
    exact second 2 (N^2) (sq_nonneg _) hM2
  have hy3 : |J*J1*y| ≤ B*P 3 := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg hJ hJ1)]
    have heq : J*J1 = (N*(N*(N-1)))*W^(4*m-3) := by
      dsimp only [J,J1,N]
      rw [show 4*m-3 = (2*m-1)+(2*m-2) by ring,Real.rpow_add hW]
      ring
    rw [heq]
    exact second 3 (N*(N*(N-1))) (by positivity) hNN3
  have hz3 : |J^3*z| ≤ B*P 3 := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg hJ 3)]
    dsimp only [J]
    rw [mul_pow,hW3]
    exact third 3 (N^3) (by positivity) hM3
  refine ⟨hx1,?_,?_⟩
  · have H := (abs_sub (J^2*y) (J1*x)).trans (add_le_add hy2 hx2)
    change |J^2*y-J1*x| ≤ 2*B*P 2
    linarith only [H]
  · change |J^3*z-3*J*J1*y+J2*x| ≤ 5*B*P 3
    rw [show 3*J*J1*y = 3*(J*J1*y) by ring]
    have H := (abs_add_le (J^3*z-3*(J*J1*y)) (J2*x)).trans
      (add_le_add (abs_sub (J^3*z) (3*(J*J1*y))) hx3)
    rw [abs_mul (3 : ℝ) (J*J1*y),abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at H
    linarith only [H,hz3,hy3]

end CriticalCollapse.RrChainD
