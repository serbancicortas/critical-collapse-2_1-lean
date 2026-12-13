module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.RrChainC

/-- Graph node STRIP2-DT (STRIP2-CLOSE §§3.1, 4): simultaneous transfer
of the eight source weights under outgoing-coordinate comparability.
The same factor B^(2m) works for every weight, including at V=w=0. -/
theorem strip2Dt_weightTransfer {B T V W a m : ℝ}
    (hB : 1 ≤ B) (hT : 0 ≤ T) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (ha : (3/4 : ℝ) ≤ a) (hm : 4 ≤ m) (hVW : V ≤ B*W) :
    let Q := B^(2*m)
    T^(a+2)+V^(2*m-1) ≤ Q*(T^(a+2)+W^(2*m-1)) ∧
    T^(a+1)+V^(m-1)*T^(-(1 : ℝ)/2) ≤
      Q*(T^(a+1)+W^(m-1)*T^(-(1 : ℝ)/2)) ∧
    T^(2*a+3)+T^(a+2)*V^(m-1-m/(a+2))+V^(2*m-2) ≤
      Q*(T^(2*a+3)+T^(a+2)*W^(m-1-m/(a+2))+W^(2*m-2)) ∧
    T^(2*a+2)+V^(m-2)*T^(-(1 : ℝ)/2) ≤
      Q*(T^(2*a+2)+W^(m-2)*T^(-(1 : ℝ)/2)) ∧
    T^(3*a+4)+T^(a+2)*V^(m-2-m/(a+2))+V^(2*m-3) ≤
      Q*(T^(3*a+4)+T^(a+2)*W^(m-2-m/(a+2))+W^(2*m-3)) ∧
    T^(3*a+3)+V^(m-3)*T^(-(1 : ℝ)/2)+V^(m-2-m/(a+2))*T^(a+1) ≤
      Q*(T^(3*a+3)+W^(m-3)*T^(-(1 : ℝ)/2)+W^(m-2-m/(a+2))*T^(a+1)) ∧
    T^(a+1)+V^(m-1-m/(a+2)) ≤ Q*(T^(a+1)+W^(m-1-m/(a+2))) ∧
    T^(2*a+2)+V^(m-2-m/(a+2)) ≤ Q*(T^(2*a+2)+W^(m-2-m/(a+2))) := by
  let Q := B^(2*m)
  have hQ : 1 ≤ Q := Real.one_le_rpow hB (by linarith)
  have hq0 : 0 ≤ m/(a+2) := div_nonneg (by linarith) (by linarith)
  have hq : m/(a+2) ≤ m-2 := by
    rw [div_le_iff₀ (by linarith : 0 < a+2)]
    have hp := mul_nonneg (by linarith : 0 ≤ m-4) (by linarith : 0 ≤ a+1)
    nlinarith only [hp,ha]
  have power {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 2*m) :
      V^q ≤ Q*W^q := by
    calc
      V^q ≤ (B*W)^q := Real.rpow_le_rpow hV hVW hq0
      _ = B^q*W^q := Real.mul_rpow (by linarith) hW
      _ ≤ Q*W^q := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hB hq1) (Real.rpow_nonneg hW q)
  have constant {x : ℝ} (hx : 0 ≤ x) : x ≤ Q*x := le_mul_of_one_le_left hx hQ
  have two {x y z : ℝ} (hx : 0 ≤ x) (hy : y ≤ Q*z) :
      x+y ≤ Q*(x+z) := by
    calc
      _ ≤ Q*x+Q*z := add_le_add (constant hx) hy
      _ = _ := by ring
  have three {x y z y' z' : ℝ} (hx : 0 ≤ x) (hy : y ≤ Q*y') (hz : z ≤ Q*z') :
      x+y+z ≤ Q*(x+y'+z') := by
    calc
      _ ≤ Q*(x+y')+Q*z' := add_le_add (two hx hy) hz
      _ = _ := by ring
  have term {b q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 2*m) :
      T^b*V^q ≤ Q*(T^b*W^q) := by
    calc
      _ ≤ T^b*(Q*W^q) := mul_le_mul_of_nonneg_left (power hq0 hq1)
        (Real.rpow_nonneg hT b)
      _ = _ := by ring
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact two (by positivity) (power (by linarith) (by linarith))
  · apply two (by positivity)
    simpa only [mul_comm] using term (b := -(1 : ℝ)/2) (q := m-1) (by linarith) (by linarith)
  · exact three (by positivity) (term (by linarith) (by linarith))
      (power (by linarith) (by linarith))
  · apply two (by positivity)
    simpa only [mul_comm] using term (b := -(1 : ℝ)/2) (q := m-2) (by linarith) (by linarith)
  · exact three (by positivity) (term (by linarith) (by linarith))
      (power (by linarith) (by linarith))
  · apply three (by positivity)
    · simpa only [mul_comm] using term (b := -(1 : ℝ)/2) (q := m-3) (by linarith) (by linarith)
    · simpa only [mul_comm] using term (b := a+1) (q := m-2-m/(a+2)) (by linarith) (by linarith)
  · exact two (by positivity) (power (by linarith) (by linarith))
  · exact two (by positivity) (power (by linarith) (by linarith))

end CriticalCollapse.RrChainC
