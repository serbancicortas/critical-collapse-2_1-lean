module

public import CriticalCollapse.Proofs.Near250.Arith
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic

@[expose] public section
namespace CriticalCollapse.Near256
open scoped ENNReal

/-- Graph node CTX-NEAR, clean arithmetic:
MT1 and GC at level one give an affine model bound, with no top₂ input. -/
theorem ctxNear_levelOne_conversion {C A B L P y yc f : ℝ} {Z H Hb Ψ T : ℝ≥0∞}
    (hC : 0 < C) (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L) (hP : 0 ≤ P)
    (hy : y ≤ L+54*P) (hc : yc ≤ C*(1+y)) (hMt : f ≤ 2*B*yc+1)
    (hZ : Z ≤ ENNReal.ofReal (2*A*f+1))
    (hH : H ≤ ENNReal.ofReal (L+54*P)) (hHb : Hb ≤ Z)
    (hΨ : Ψ ≤ ENNReal.ofReal C*(1+H+Hb))
    (hT : T ≤ ENNReal.ofReal C*(1+Z+Ψ)) :
    T ≤ ENNReal.ofReal
      (C*(1+(2*A*(2*B*C*(1+L+54)+1)+1)+
        C*(1+(L+54)+(2*A*(2*B*C*(1+L+54)+1)+1)))) * (1+ENNReal.ofReal P) := by
  let z := 2*A*(2*B*C*(1+L+54)+1)+1
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hyc' : yc ≤ C*(1+L+54)*(1+P) := by
    calc yc ≤ C*(1+y) := hc
      _ ≤ C*(1+(L+54*P)) := by gcongr
      _ ≤ C*((1+L+54)*(1+P)) := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        nlinarith only [hP,mul_nonneg hL hP]
      _ = _ := by ring
  have hf' : f ≤ (2*B*C*(1+L+54)+1)*(1+P) := by
    calc f ≤ 2*B*yc+1 := hMt
      _ ≤ 2*B*(C*(1+L+54)*(1+P))+1 := by gcongr
      _ ≤ _ := by nlinarith only [hP]
  have hz' : 2*A*f+1 ≤ z*(1+P) := by
    calc 2*A*f+1 ≤ 2*A*((2*B*C*(1+L+54)+1)*(1+P))+1 := by gcongr
      _ ≤ _ := by dsimp [z]; nlinarith only [hP]
  have hZ' : Z ≤ ENNReal.ofReal z*(1+ENNReal.ofReal P) := by
    apply hZ.trans ((ENNReal.ofReal_le_ofReal hz').trans_eq ?_)
    rw [ENNReal.ofReal_mul hz0, ENNReal.ofReal_add zero_le_one hP, ENNReal.ofReal_one]
  have hW : (1:ℝ≥0∞) ≤ 1+ENNReal.ofReal P := le_self_add
  have hLP : 0 ≤ L+54 := by positivity
  have hH' : H ≤ ENNReal.ofReal (L+54)*(1+ENNReal.ofReal P) := by
    apply hH.trans ((ENNReal.ofReal_le_ofReal (show L+54*P ≤ (L+54)*(1+P) by
      nlinarith only [hP,mul_nonneg hL hP])).trans_eq ?_)
    rw [ENNReal.ofReal_mul hLP, ENNReal.ofReal_add zero_le_one hP, ENNReal.ofReal_one]
  have hΨ' : Ψ ≤ ENNReal.ofReal (C*(1+(L+54)+z))*(1+ENNReal.ofReal P) := by
    calc Ψ ≤ _ := hΨ
      _ ≤ ENNReal.ofReal C*((1+ENNReal.ofReal P)+ENNReal.ofReal (L+54)*(1+ENNReal.ofReal P)+
          ENNReal.ofReal z*(1+ENNReal.ofReal P)) := by
        exact mul_le_mul_right (add_le_add (add_le_add hW hH') (hHb.trans hZ')) _
      _ = _ := by
        rw [(Near250.ofReal_mul_one_add_add hC.le hLP hz0).symm]
        ring
  calc T ≤ _ := hT
    _ ≤ ENNReal.ofReal C*((1+ENNReal.ofReal P)+ENNReal.ofReal z*(1+ENNReal.ofReal P)+
        ENNReal.ofReal (C*(1+(L+54)+z))*(1+ENNReal.ofReal P)) :=
      mul_le_mul_right (add_le_add (add_le_add hW hZ') hΨ') _
    _ = _ := by
      have he := (Near250.ofReal_mul_one_add_add hC.le hz0
        (show 0 ≤ C*(1+(L+54)+z) by positivity)).symm
      rw [he]
      ring

/-- Graph node CTX-NEAR: the explicit
level-one assembly coefficient is positive before all developments. -/
theorem ctxNear_levelOne_constant_pos {C A B L : ℝ}
    (hC : 0 < C) (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L) :
    0 < C*(1+(2*A*(2*B*C*(1+L+54)+1)+1)+
      C*(1+(L+54)+(2*A*(2*B*C*(1+L+54)+1)+1))) := by positivity

end CriticalCollapse.Near256
