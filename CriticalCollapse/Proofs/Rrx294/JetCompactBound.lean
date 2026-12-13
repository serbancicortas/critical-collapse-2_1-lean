module

public import CriticalCollapse.Proofs.Rrx294.JetCompact

@[expose] public section
namespace CriticalCollapse.Rrx294
open Elem

/-- Graph node STRIP2-J, J-K algebra:
the two literal J-U majorants imply the compact-epsilon estimate with
coefficient 8C when the outgoing strip width is at most one. Both source
T losses are retained. This is an intermediate implication, not the
unproved J-U transport estimate. -/
theorem strip2J_compactBound_of_weighted {n : ℕ} (hn : 4 ≤ n)
    {a eps epsA U W C L R : ℝ} (ha : (7 / 8 : ℝ) ≤ a)
    (heA : 0 < epsA) (he : epsA ≤ eps) (hU : 0 ≤ U) (hU1 : U ≤ 1)
    (hW : 0 ≤ W) (hW1 : W ≤ 1) (hC : 0 ≤ C)
    (hJ3 : |L| ≤ C * |uEps eps| ^ (-(1 / (4 * (n : ℝ) - 2))) *
      (U ^ (3*a+3) + W ^ ((n : ℝ)-2-(n : ℝ)/(a+2)) +
        W ^ ((n : ℝ)-3) * |uEps eps| ^ (-(1/2 : ℝ))))
    (hJ4 : |R| ≤ C * |uEps eps| ^ (-(1 / (4 * (n : ℝ) - 2))) *
      (U ^ (4*a+5) + U ^ (a+2) * W ^ ((n : ℝ)-2-(n : ℝ)/(a+2)) +
        W ^ ((n : ℝ)-3) + (U ^ (a+2) + W ^ (2*(n : ℝ)-1)) *
          W ^ ((n : ℝ)-3) * |uEps eps| ^ (-(1/2 : ℝ)))) :
    |L| + |R| ≤ (8*C) * (2 : ℝ) ^ ((n : ℝ) / ((2*(n : ℝ)-1)*epsA)) ∧
    (8*C) * (2 : ℝ) ^ ((n : ℝ) / ((2*(n : ℝ)-1)*epsA)) ≤
      (8*C) * (2 : ℝ) ^ (4/(7*epsA)) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have heps : 0 < eps := heA.trans_le he
  have hT : 0 < |uEps eps| := abs_pos.mpr (uEps_neg heps).ne
  have hT1 : |uEps eps| ≤ 1 := by
    rw [abs_uEps]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
      have hh : 0 ≤ 1 / eps := (one_div_pos.mpr heps).le
      exact neg_nonpos.mpr hh)
  have hhalf : 1 ≤ |uEps eps| ^ (-(1/2 : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hT hT1 (by norm_num)
  have hu3 := Real.rpow_le_one hU hU1 (show 0 ≤ 3*a+3 by linarith)
  have hu4 := Real.rpow_le_one hU hU1 (show 0 ≤ 4*a+5 by linarith)
  have huh := Real.rpow_le_one hU hU1 (show 0 ≤ a+2 by linarith)
  have hwβ := Real.rpow_le_one hW hW1 (show 0 ≤ (n : ℝ)-2-(n : ℝ)/(a+2) by
    linarith [strip2J_exponentMargin hn ha])
  have hwn := Real.rpow_le_one hW hW1 (show 0 ≤ (n : ℝ)-3 by linarith)
  have hw2 := Real.rpow_le_one hW hW1 (show 0 ≤ 2*(n : ℝ)-1 by linarith)
  have hprod : U ^ (a+2) * W ^ ((n : ℝ)-2-(n : ℝ)/(a+2)) ≤ 1 := by
    have hh := mul_le_mul huh hwβ (Real.rpow_nonneg hW _) (by norm_num : (0 : ℝ) ≤ 1)
    simpa only [one_mul, mul_one] using hh
  have hprod2 : (U ^ (a+2) + W ^ (2*(n : ℝ)-1)) * W ^ ((n : ℝ)-3) ≤ 2 := by
    have hsum : U ^ (a+2) + W ^ (2*(n : ℝ)-1) ≤ 2 := by linarith
    have hh := mul_le_mul hsum hwn (Real.rpow_nonneg hW _) (by norm_num : (0 : ℝ) ≤ 2)
    simpa only [mul_one] using hh
  have hb3 : U ^ (3*a+3) + W ^ ((n : ℝ)-2-(n : ℝ)/(a+2)) +
      W ^ ((n : ℝ)-3) * |uEps eps| ^ (-(1/2 : ℝ)) ≤
      3 * |uEps eps| ^ (-(1/2 : ℝ)) := by
    nlinarith [mul_le_mul_of_nonneg_right hwn (Real.rpow_nonneg hT.le (-(1/2 : ℝ)))]
  have hb4 : U ^ (4*a+5) + U ^ (a+2) * W ^ ((n : ℝ)-2-(n : ℝ)/(a+2)) +
      W ^ ((n : ℝ)-3) + (U ^ (a+2) + W ^ (2*(n : ℝ)-1)) *
        W ^ ((n : ℝ)-3) * |uEps eps| ^ (-(1/2 : ℝ)) ≤
      5 * |uEps eps| ^ (-(1/2 : ℝ)) := by
    nlinarith [mul_le_mul_of_nonneg_right hprod2 (Real.rpow_nonneg hT.le (-(1/2 : ℝ)))]
  have hcp : 0 ≤ C * |uEps eps| ^ (-(1/(4*(n : ℝ)-2))) := by positivity
  have hraw : |L| + |R| ≤ 8*C *
      (|uEps eps| ^ (-(1/(4*(n : ℝ)-2))) * |uEps eps| ^ (-(1/2 : ℝ))) := by
    nlinarith [mul_le_mul_of_nonneg_left hb3 hcp, mul_le_mul_of_nonneg_left hb4 hcp]
  have hloss := strip2J_compactLoss hn heA he
  exact ⟨hraw.trans (mul_le_mul_of_nonneg_left hloss.1 (by positivity)),
    mul_le_mul_of_nonneg_left hloss.2 (by positivity)⟩

end CriticalCollapse.Rrx294
