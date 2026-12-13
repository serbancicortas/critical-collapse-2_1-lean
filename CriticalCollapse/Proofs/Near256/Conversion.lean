module

public import CriticalCollapse.Proofs.Near250.Arith
public import CriticalCollapse.Proofs.Ari262.Arith
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic

@[expose] public section
namespace CriticalCollapse.Near256
open scoped ENNReal
open Near250

/-- Graph node CTX-NEAR: clean extended-real assembly of
GC(a,b,c), MT2(a,b), and the cone bounds. The inputs are intermediate estimates,
not additional hypotheses of the source node. -/
theorem ctxNear_levelTwo_conversion
    {C C₀ C₁ A k p tc yc Scn : ℝ} {Y S H Z W P Q B U V : ℝ≥0∞}
    (hC : 0 < C) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hA : 0 < A)
    (hk : 0 ≤ k) (hp : 0 ≤ p) (htc : 0 ≤ tc)
    (hScn : 0 ≤ Scn) (hZ : Z ≠ ⊤) (hzScn : Z.toReal ≤ Scn)
    (hW : 1 ≤ W)
    (hseg : Y + S + H ≤ ENNReal.ofReal C₀ * W)
    (hc : ENNReal.ofReal yc ≤ ENNReal.ofReal C * (1 + Y + S) +
      ENNReal.ofReal C * ENNReal.ofReal (p*tc))
    (hMa : Scn ≤ A*yc + 1) (hMb : tc ≤ 2*Scn + 30*k^5)
    (hθ : A*C*p*2 ≤ 1/2)
    (hU : U ≤ ENNReal.ofReal tc)
    (hV : V ≤ ENNReal.ofReal C₁ * (1 + ENNReal.ofReal tc + Z))
    (hP : P + Q ≤ ENNReal.ofReal C * (1 + S + H + U + V))
    (hB : B ≤ ENNReal.ofReal C * (1 + ENNReal.ofReal tc + Z + P + Q)) :
    B ≤ ENNReal.ofReal
      (C*(1 + (2*(2*A*C + 15*k^5 + 2) + 30*k^5) + (2*A*C + 15*k^5 + 2) +
        2*C*(3 + (2*(2*A*C + 15*k^5 + 2) + 30*k^5) +
          C₁*(1 + (2*(2*A*C + 15*k^5 + 2) + 30*k^5) + (2*A*C + 15*k^5 + 2))))*(1+C₀)) * W := by
  let B₁ := 2*A*C + 15*k^5 + 2
  let B₂ := 2*B₁ + 30*k^5
  let B₃ := C*(1+B₂+B₁+2*C*(3+B₂+C₁*(1+B₂+B₁)))
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hB₂ : 0 ≤ B₂ := by dsimp [B₂]; positivity
  have hB₃ : 0 < B₃ := by dsimp [B₃]; positivity
  have hCT : 0 < B₃*(1+C₀) := by positivity
  change B ≤ ENNReal.ofReal (B₃*(1+C₀)) * W
  by_cases hw : W = ⊤
  · rw [hw, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hCT).ne']
    exact le_top
  have hfinite := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw) hseg
  obtain ⟨hYS, hH⟩ := ENNReal.add_ne_top.1 hfinite
  obtain ⟨hY, hS⟩ := ENNReal.add_ne_top.1 hYS
  let y := Y.toReal
  let s := S.toReal
  let h := H.toReal
  let z := Z.toReal
  let w := W.toReal
  have hy : 0 ≤ y := ENNReal.toReal_nonneg
  have hs : 0 ≤ s := ENNReal.toReal_nonneg
  have hh : 0 ≤ h := ENNReal.toReal_nonneg
  have hz : 0 ≤ z := ENNReal.toReal_nonneg
  have heY : Y = ENNReal.ofReal y := (ENNReal.ofReal_toReal hY).symm
  have heS : S = ENNReal.ofReal s := (ENNReal.ofReal_toReal hS).symm
  have heH : H = ENNReal.ofReal h := (ENNReal.ofReal_toReal hH).symm
  have heZ : Z = ENNReal.ofReal z := (ENNReal.ofReal_toReal hZ).symm
  have heW : W = ENNReal.ofReal w := (ENNReal.ofReal_toReal hw).symm
  have hw1 : 1 ≤ w := by
    have := ENNReal.toReal_mono hw hW
    simpa only [ENNReal.toReal_one] using this
  have hsegR : y+s+h ≤ C₀*w := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC₀.le (zero_le_one.trans hw1))).mp
    rw [ENNReal.ofReal_add (add_nonneg hy hs) hh, ENNReal.ofReal_add hy hs,
      ENNReal.ofReal_mul hC₀.le, ← heY, ← heS, ← heH, ← heW]
    exact hseg
  have hcR : yc ≤ C*(1+y+s) + C*(p*tc) := by
    apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg
      (mul_nonneg hC.le (by linarith)) (mul_nonneg hC.le (mul_nonneg hp htc)))).mp
    rw [ENNReal.ofReal_add (mul_nonneg hC.le (by linarith))
      (mul_nonneg hC.le (mul_nonneg hp htc)),
      ← ofReal_mul_one_add_add hC.le hy hs, ENNReal.ofReal_mul hC.le, ← heY, ← heS]
    exact hc
  let v := C₁*(1+tc+z)
  let q := C*(1+s+h+tc+v)
  have hv : 0 ≤ v := mul_nonneg hC₁.le (by linarith)
  have hq : 0 ≤ q := mul_nonneg hC.le (by linarith)
  have hV' : V ≤ ENNReal.ofReal v := by
    rw [heZ, ofReal_mul_one_add_add hC₁.le htc hz] at hV
    exact hV
  have hPQ : P+Q ≤ ENNReal.ofReal q := by
    calc P+Q ≤ _ := hP
      _ ≤ ENNReal.ofReal C * (1+ENNReal.ofReal s+ENNReal.ofReal h+
          ENNReal.ofReal tc+ENNReal.ofReal v) :=
        mul_le_mul_right (add_le_add (add_le_add (add_le_add (add_le_add le_rfl
          (le_of_eq heS)) (le_of_eq heH)) hU) hV') _
      _ = ENNReal.ofReal q := ofReal_mul_one_add5 hC.le hs hh htc hv
  have hB' : B ≤ ENNReal.ofReal (C*(1+tc+z+q+q)) := by
    calc B ≤ _ := hB
      _ ≤ ENNReal.ofReal C * (1+ENNReal.ofReal tc+ENNReal.ofReal z+
          ENNReal.ofReal q+ENNReal.ofReal q) := by
        rw [heZ]
        exact mul_le_mul_right (add_le_add
          (add_le_add le_rfl (le_self_add.trans hPQ)) (le_add_self.trans hPQ)) _
      _ = _ := ofReal_mul_one_add5 hC.le htc hz hq hq
  have hfinal : C*(1+tc+z+q+q) ≤ B₃*(1+C₀)*w :=
    ctxNear_levelTwo_arith' hC hC₁ hA hk hp hy hs hh hScn
      hzScn hw1 hsegR hcR hMa hMb hθ
  calc B ≤ _ := hB'
    _ ≤ ENNReal.ofReal (B₃*(1+C₀)*w) := ENNReal.ofReal_le_ofReal hfinal
    _ = _ := by rw [ENNReal.ofReal_mul hCT.le, ← heW]

end CriticalCollapse.Near256
