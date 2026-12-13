module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.RrChainD

/-- Analytic product calculation for STRIP2-J (STRIP2-CLOSE section 5.2):
all five outgoing lapse products, retaining the denominator through
u*Y^2=t*X and the transition bound t*Z<=loss*Y. The loss is a standing
parameter and is not suppressed in the quotient products. -/
theorem strip2J_dimensionlessDataProducts {X Y Z u t ell loss : ℝ}
    (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 ≤ Y) (hY1 : Y ≤ 1)
    (hZ : 0 ≤ Z) (hZ1 : Z ≤ 1) (hu : 0 ≤ u) (ht : 0 ≤ t)
    (hut : u+t = 1) (hrel : u*Y^2 = t*X)
    (hell : ell = u*(X+Y)^2/X) (hloss : 1 ≤ loss)
    (htransition : t*Z ≤ loss*Y) :
    (X+Y)^2*(X+Z) ≤ 24*loss*(X^3+Y+X*Z) ∧
    u*(X+Y)*(X^2+Y)*(X+Z)/X ≤ 24*loss*(X^3+Y+X*Z) ∧
    ell*(u*(X+Z)+t)*(X+Z) ≤ 24*loss*(X^3+Y+X*Z) ∧
    ell*(X^2+Z) ≤ 24*loss*(X^3+Y+X*Z) ∧
    ell^2*(X+Z) ≤ 24*loss*(X^3+Y+X*Z) := by
  have hu1 : u ≤ 1 := by linarith only [hut,ht]
  have ht1 : t ≤ 1 := by linarith only [hut,hu]
  have hX0 := hX.le
  have hL0 : 0 ≤ loss := by linarith only [hloss]
  have hX2 : X^2 ≤ X := by nlinarith only [hX0,hX1]
  have hY2 : Y^2 ≤ Y := by nlinarith only [hY,hY1]
  have htX : t*X ≤ Y := by
    rw [← hrel]
    exact (mul_le_mul_of_nonneg_left hY2 hu).trans (mul_le_of_le_one_left hY hu1)
  have hXY : X*Y ≤ Y := mul_le_of_le_one_left hY hX1
  have hYZ : Y*Z ≤ Y := mul_le_of_le_one_right hY hZ1
  have hXZ : 0 ≤ X*Z := by positivity
  have hX3 : 0 ≤ X^3 := by positivity
  have hYloss : Y ≤ loss*Y := le_mul_of_one_le_left hY hloss
  have hXloss : X^3 ≤ loss*X^3 := le_mul_of_one_le_left hX3 hloss
  have hXZloss : X*Z ≤ loss*(X*Z) := le_mul_of_one_le_left hXZ hloss
  have hX2Z : X^2*Z ≤ X*Z := mul_le_mul_of_nonneg_right hX2 hZ
  have hXY2 : X*Y^2 ≤ Y :=
    (mul_le_mul_of_nonneg_left hY2 hX0).trans hXY
  have hY2Z : Y^2*Z ≤ Y :=
    (mul_le_mul_of_nonneg_right hY2 hZ).trans hYZ
  have hell0 : 0 ≤ ell := by rw [hell]; positivity
  have hellb : ell ≤ 2*(X+t) := by
    rw [hell,div_le_iff₀ hX]
    have hs : (X+Y)^2 ≤ 2*(X^2+Y^2) := by nlinarith only [sq_nonneg (X-Y)]
    have hm := mul_le_mul_of_nonneg_left hs hu
    have hx := mul_le_mul_of_nonneg_right hu1 (sq_nonneg X)
    nlinarith only [hm,hx,hrel]
  have hellsq : ell^2 ≤ 8*(X^2+t^2) := by
    have H := pow_le_pow_left₀ hell0 hellb 2
    nlinarith only [H,sq_nonneg (X-t)]
  have htX2 : t*X^2 ≤ Y := (mul_le_mul_of_nonneg_left hX2 ht).trans htX
  have htXZ : t*X*Z ≤ Y :=
    (mul_le_mul_of_nonneg_right htX hZ).trans hYZ
  have ht2X : t^2*X ≤ Y := by
    calc
      _ = t*(t*X) := by ring
      _ ≤ 1*Y := by gcongr
      _ = Y := one_mul _
  have ht2Z : t^2*Z ≤ loss*Y := by
    calc
      _ = t*(t*Z) := by ring
      _ ≤ 1*(loss*Y) := by gcongr
      _ = loss*Y := one_mul _
  have huX3 : u*X^3 ≤ X^3 := mul_le_of_le_one_left hX3 hu1
  have huX2Z : u*X^2*Z ≤ X*Z := by
    calc
      _ = u*(X^2*Z) := by ring
      _ ≤ 1*(X*Z) := by gcongr
      _ = X*Z := one_mul _
  have huXZ2 : u*X*Z^2 ≤ X*Z := by
    have hz2 : Z^2 ≤ Z := by nlinarith only [hZ,hZ1]
    calc
      _ = u*X*(Z^2) := by ring
      _ ≤ 1*X*Z := by gcongr
      _ = X*Z := by ring
  have huX2Y : u*X^2*Y ≤ Y := by
    calc
      _ ≤ 1*1*Y := by gcongr; exact hX2.trans hX1
      _ = Y := by ring
  have huXYZ : u*X*Y*Z ≤ Y := by
    calc
      _ ≤ 1*1*Y*1 := by gcongr
      _ = Y := by ring
  have huXY : u*X*Y ≤ Y := by
    calc
      _ ≤ 1*1*Y := by gcongr
      _ = Y := by ring
  have huYZ : u*Y*Z ≤ Y := by
    calc
      _ ≤ 1*Y*1 := by gcongr
      _ = Y := by ring
  have hutX2 : u*t*X^2 ≤ Y := by
    calc
      _ = u*(t*X^2) := by ring
      _ ≤ 1*Y := by gcongr
      _ = Y := one_mul _
  have hutXZ : u*t*X*Z ≤ Y := by
    calc
      _ = u*(t*X*Z) := by ring
      _ ≤ 1*Y := by gcongr
      _ = Y := one_mul _
  have hutZ2 : u*t*Z^2 ≤ loss*Y := by
    calc
      _ = u*(t*Z)*Z := by ring
      _ ≤ 1*(loss*Y)*1 := by gcongr
      _ = loss*Y := by ring
  refine ⟨?_,?_,?_,?_,?_⟩
  · have HS := mul_le_mul_of_nonneg_right
      (show (X+Y)^2 ≤ 2*(X^2+Y^2) by nlinarith only [sq_nonneg (X-Y)])
      (show 0 ≤ X+Z by positivity)
    nlinarith only [HS,hX2Z,hXY2,hY2Z,hXloss,hXZloss,hYloss,hX3,hXZ,hY]
  · have he : u*(X+Y)*(X^2+Y)*(X+Z)/X =
        u*X^3+u*X^2*Z+u*X^2*Y+u*X*Y*Z+u*X*Y+u*Y*Z+t*X+t*Z := by
      apply (div_eq_iff hX.ne').mpr
      nlinarith only [hrel,congrArg (fun q : ℝ => q*X) hrel,
        congrArg (fun q : ℝ => q*Z) hrel]
    rw [he]
    nlinarith only [huX3,huX2Z,huX2Y,huXYZ,huXY,huYZ,htX,htransition,
      hXloss,hXZloss,hYloss,hX3,hXZ,hY]
  · have HS := mul_le_mul_of_nonneg_right hellb
      (show 0 ≤ (u*(X+Z)+t)*(X+Z) by positivity)
    nlinarith only [HS,huX3,huX2Z,huXZ2,htX2,htXZ,hutX2,hutXZ,hutZ2,
      ht2X,ht2Z,hXloss,hXZloss,hYloss,hX3,hXZ,hY]
  · have HS := mul_le_mul_of_nonneg_right hellb (show 0 ≤ X^2+Z by positivity)
    nlinarith only [HS,htX2,htransition,hXloss,hXZloss,hYloss,hX3,hXZ,hY]
  · have HS := mul_le_mul_of_nonneg_right hellsq (show 0 ≤ X+Z by positivity)
    nlinarith only [HS,hX2Z,ht2X,ht2Z,hXloss,hXZloss,hYloss,hX3,hXZ,hY]

end CriticalCollapse.RrChainD
