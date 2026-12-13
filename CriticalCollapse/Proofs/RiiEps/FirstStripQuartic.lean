module

public import CriticalCollapse.Proofs.RiiEps.FirstStripExponents

@[expose] public section

namespace CriticalCollapse.RiiEps

/-- Graph node RIIE1-BD (review C-EXP): every positive-V monomial in
the full quartic expansion fits the printed -10 bound, with the V loss
placed only on terms which already contain a positive V power. -/
theorem first_strip_quartic_parts {n U W loss vLoss : ℝ} {k : ℕ}
    (hn : 4 ≤ n) (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 < W) (hW1 : W ≤ 1)
    (hWU : W ≤ U^((3-1/(2*n))/(2*n))) (hk : 1 ≤ k) (hk4 : k ≤ 4)
    (hloss : 0 ≤ loss) (hloss1 : loss ≤ (1/100 : ℝ)) (hv : vLoss ≤ loss) :
    (U^(-(1 : ℝ)))^(4-k)*(W^(n-1)*U^(-(1-1/(2*n))-5/2))^k*
      U^(-loss)*W^(-vLoss) ≤ W*U^(-(10 : ℝ)) := by
  have hUk : (U^(-(1 : ℝ)))^(4-k) = U^(-((4-k : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hU.le]
    congr 1
    ring
  have hWk : (W^(n-1))^k = W^((n-1)*(k : ℝ)) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hW.le]
  have hVk : (U^(-(1-1/(2*n))-5/2))^k = U^((-(1-1/(2*n))-5/2)*(k : ℝ)) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hU.le]
  have hid : (U^(-(1 : ℝ)))^(4-k)*(W^(n-1)*U^(-(1-1/(2*n))-5/2))^k*
      U^(-loss)*W^(-vLoss) =
      W^((k : ℝ)*(n-1)-vLoss)*U^(-4-(k : ℝ)*((1-1/(2*n))+3/2)-loss) := by
    rw [mul_pow,hUk,hWk,hVk]
    have hkcast : ((4-k : ℕ) : ℝ) = 4-(k : ℝ) := by norm_cast
    rw [hkcast]
    calc
      _ = (W^((n-1)*(k : ℝ))*W^(-vLoss))*
          (U^(-(4-(k : ℝ)))*U^((-(1-1/(2*n))-5/2)*(k : ℝ))*U^(-loss)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hW,← Real.rpow_add hU,← Real.rpow_add hU]
        congr 1 <;> congr 1 <;> ring
  rw [hid]
  have hmon : W^((k : ℝ)*(n-1)-vLoss) ≤ W^((k : ℝ)*(n-1)-loss) :=
    Real.rpow_le_rpow_of_exponent_ge hW hW1 (by linarith)
  exact (mul_le_mul_of_nonneg_right hmon (by positivity)).trans
    (first_strip_quartic_monomial hn hU hU1 hW hWU
      (by exact_mod_cast hk) (by exact_mod_cast hk4) hloss hloss1)

/-- Graph node RIIE1-BD (review C-EXP): the entire quartic size
majorant and the differentiated quartic majorant have the required printed
weights. No outgoing-coordinate loss is attached to the pure-U term. -/
theorem first_strip_quartic_majorants {n U W eta loss : ℝ}
    (hn : 4 ≤ n) (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 < W) (hW1 : W ≤ 1)
    (hWU : W ≤ U^((3-1/(2*n))/(2*n)))
    (hloss : 0 ≤ loss) (hloss1 : loss ≤ (1/100 : ℝ)) (heta : loss ≤ eta) :
    let X := U^(-(1 : ℝ))
    let Y := W^(n-1)*U^(-(1-1/(2*n))-5/2)
    let A := U^(-4-eta)
    let B := W*U^(-(10 : ℝ))
    (X+Y)^4*U^(-loss) ≤ 8*(A+B) ∧
    (X+Y)^3*U^(-loss)*(X+W^(-loss)*Y) ≤ 12*(A+B) := by
  let X := U^(-(1 : ℝ))
  let Y := W^(n-1)*U^(-(1-1/(2*n))-5/2)
  let A := U^(-4-eta)
  let B := W*U^(-(10 : ℝ))
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hfree : X^4*U^(-loss) ≤ A := by
    dsimp [X,A]
    rw [← Real.rpow_natCast,← Real.rpow_mul hU.le,← Real.rpow_add hU]
    exact Real.rpow_le_rpow_of_exponent_ge hU hU1 (by norm_num; linarith)
  have hM (k : ℕ) (hk : 1 ≤ k) (hk4 : k ≤ 4) (vl : ℝ) (hvl : vl ≤ loss) :
      X^(4-k)*Y^k*U^(-loss)*W^(-vl) ≤ B :=
    first_strip_quartic_parts hn hU hU1 hW hW1 hWU hk hk4 hloss hloss1 hvl
  have h4 : Y^4*U^(-loss) ≤ B := by
    simpa using hM 4 (by omega) (by omega) 0 hloss
  have h1l : X^3*Y*U^(-loss)*W^(-loss) ≤ B := by
    simpa using hM 1 (by omega) (by omega) loss le_rfl
  have h3 : X*Y^3*U^(-loss) ≤ B := by
    simpa using hM 3 (by omega) (by omega) 0 hloss
  have h4l : Y^4*U^(-loss)*W^(-loss) ≤ B := by
    simpa using hM 4 (by omega) (by omega) loss le_rfl
  have hp4 := mul_le_mul_of_nonneg_right (add_pow_le hX hY 4) (Real.rpow_nonneg hU.le (-loss))
  have hp3 := mul_le_mul_of_nonneg_right (add_pow_le hX hY 3)
    (show 0 ≤ U^(-loss)*(X+W^(-loss)*Y) by positivity)
  norm_num only [Nat.reduceSub,pow_one] at hp4 hp3
  constructor
  · nlinarith only [hp4,hfree,h4]
  · nlinarith only [hp3,hfree,h1l,h3,h4l,hA,hB]

end CriticalCollapse.RiiEps
