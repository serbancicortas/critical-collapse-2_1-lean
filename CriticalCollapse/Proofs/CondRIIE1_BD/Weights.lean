module

public import CriticalCollapse.Proofs.RiiEps.FirstStripBondiIIFWeights
public import CriticalCollapse.Proofs.RiiEps.FirstStripBondiLogWeights
public import CriticalCollapse.Proofs.RiiEps.FirstStripPairedUniformLog

@[expose] public section

namespace CriticalCollapse.Cond.BondiDifference

open Set RiiEps

set_option autoImplicit false

theorem matchingScalarWeight {n a θ L x W : ℝ}
    (hn : 4 ≤ n) (ha : 0 ≤ a) (hθ : θ ≤ 1/4) (hL : 0 < L)
    (hx : 0 < x) (hx1 : x ≤ 1) (hW : 0 < W) (hwidth : L*x^(a+2) ≤ W^(2*n)) :
    x^(a+1-2*θ) ≤ (L^((n-1)/(2*n)))⁻¹ * W^(n-1)*x^(-(1/2:ℝ)) := by
  let d := (n-1)/(2*n)
  have hn0 : 0 < 2*n := by linarith
  have hd0 : 0 ≤ d := div_nonneg (by linarith) hn0.le
  have hd1 : d ≤ 1/2 := (div_le_iff₀ hn0).2 (by linarith)
  have hexp : (a+2)*d ≤ a+3/2-2*θ := by
    have h := mul_le_mul_of_nonneg_left hd1 (show 0 ≤ a+2 by linarith)
    linarith
  have hh := Real.rpow_le_rpow (by positivity : 0 ≤ L*x^(a+2)) hwidth hd0
  rw [Real.mul_rpow hL.le (by positivity),← Real.rpow_mul hx.le,← Real.rpow_mul hW.le,
    show 2*n*d = n-1 by dsimp [d]; field_simp] at hh
  have hP : x^(a+3/2-2*θ) ≤ (L^d)⁻¹*W^(n-1) :=
    (Real.rpow_le_rpow_of_exponent_ge hx hx1 hexp).trans
      ((le_inv_mul_iff₀ (Real.rpow_pos_of_pos hL d)).mpr (by simpa [mul_comm] using hh))
  calc
    _ = x^(a+3/2-2*θ)*x^(-(1/2:ℝ)) := by rw [← Real.rpow_add hx]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hP (by positivity)

theorem chartRadiusCompare {M a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlog : |Real.log (a/b)| ≤ M) : a ≤ Real.exp M*b ∧ b ≤ Real.exp M*a := by
  have h := abs_le.mp hlog
  constructor
  · have hE := Real.exp_le_exp.mpr h.2
    rw [Real.exp_log (div_pos ha hb)] at hE
    exact (div_le_iff₀ hb).mp hE
  · have hE := Real.exp_le_exp.mpr (by linarith [h.1] : -Real.log (a/b) ≤ M)
    rw [Real.exp_neg,Real.exp_log (div_pos ha hb),inv_div] at hE
    exact (div_le_iff₀ ha).mp hE

theorem radialSize {x W n a C B rv pv : ℝ} (hx : 0 < x) (hB : 0 < B)
    (hr : x^(a+2)/B ≤ rv)
    (hp : |pv| ≤ C*(W^(n-1)*x^(-(1/2:ℝ))+x^(a+1))) :
    |pv/rv| ≤ (C*B)*(x^(-(1:ℝ))+W^(n-1)*x^(-a-5/2)) := by
  have hpos : 0 < x^(a+2)/B := div_pos (Real.rpow_pos_of_pos hx _) hB
  rw [abs_div,abs_of_pos (hpos.trans_le hr)]
  calc
    _ ≤ C*(W^(n-1)*x^(-(1/2:ℝ))+x^(a+1))/(x^(a+2)/B) :=
      (div_le_div_of_nonneg_left (abs_nonneg _) hpos hr).trans
        (div_le_div_of_nonneg_right hp hpos.le)
    _ = _ := by
      rw [div_div_eq_mul_div]
      have h₁ : x^(-(1/2:ℝ))/x^(a+2) = x^(-a-5/2) := by rw [← Real.rpow_sub hx]; congr 1; ring
      have h₂ : x^(a+1)/x^(a+2) = x^(-(1:ℝ)) := by rw [← Real.rpow_sub hx]; congr 1; ring
      calc
        _ = C*B*(x^(a+1)/x^(a+2)+W^(n-1)*(x^(-(1/2:ℝ))/x^(a+2))) := by ring
        _ = _ := by rw [h₁,h₂]

end CriticalCollapse.Cond.BondiDifference
