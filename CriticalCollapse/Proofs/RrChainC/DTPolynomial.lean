module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.RrChainC

/-- Graph node STRIP2-DT (STRIP2-CLOSE §3.3 and §4.4): the complete
dimensionless product calculation. Here X=W T^(a+1), Y=W^n T^(-1/2),
Z=W^(n-n/(a+2)), u=T^(a+2)/D, t=W^(2n-1)/D and ell=W T P1^2/D.
The identity u Y^2=t X retains the denominator in every quotient.
All ten data products and the second lapse product are bounded together. -/
theorem strip2Dt_dimensionlessProducts {X Y Z u t ell : ℝ}
    (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 ≤ Y) (hY1 : Y ≤ 1)
    (hYZ : Y ≤ Z) (hZ1 : Z ≤ 1)
    (hu : 0 ≤ u) (ht : 0 ≤ t) (hut : u+t = 1)
    (hrel : u*Y^2 = t*X) (hell : ell = u*(X+Y)^2/X) :
    u*(X+Y)^2 ≤ 2*(u*(X+Z)+t)*X ∧
    u*(X+Y)^3 ≤ 4*X*(X^2+Y) ∧
    (X+Y)^2 ≤ 6*(u*X^2+u*Z+t) ∧
    u*(X+Y)*(X^2+Y) ≤ 2*X*(u*X^2+u*Z+t) ∧
    ell*(u*(X+Z)+t) ≤ 6*(u*X^2+u*Z+t) ∧
    ell^2 ≤ 16*(u*X^2+u*Z+t) ∧
    (X+Y)^3 ≤ 4*(X^3+Y+X*Z) ∧
    ell*(X^2+Y) ≤ 6*(X^3+Y+X*Z) ∧
    ell*(X+Y)*(u*(X+Z)+t) ≤ 20*(X^3+Y+X*Z) ∧
    ell^2*(X+Y) ≤ 24*(X^3+Y+X*Z) ∧
    ell*(X+Z) ≤ 6*(X^2+Z) := by
  have hZ : 0 ≤ Z := hY.trans hYZ
  have hu1 : u ≤ 1 := by linarith
  have ht1 : t ≤ 1 := by linarith
  have hX0 := hX.le
  have hXsq : X^2 ≤ X := by nlinarith only [hX.le,hX1]
  have hYsq : Y^2 ≤ Y := by nlinarith only [hY,hY1]
  have hXsq1 : X^2 ≤ 1 := hXsq.trans hX1
  have htX : t*X ≤ Y := by
    calc
      t*X = u*Y^2 := hrel.symm
      _ ≤ 1*Y := mul_le_mul hu1 hYsq (sq_nonneg Y) (by norm_num)
      _ = Y := one_mul Y
  have hsquare : (X+Y)^2 ≤ 2*(X^2+Y^2) := by linarith only [sq_nonneg (X-Y)]
  have hcube : (X+Y)^3 ≤ 4*(X^3+Y^3) := by
    linarith only [mul_nonneg (by positivity : 0 ≤ X+Y) (sq_nonneg (X-Y))]
  have hell0 : 0 ≤ ell := by rw [hell]; positivity
  have hellb : ell ≤ 2*(X+t) := by
    rw [hell, div_le_iff₀ hX]
    have hh := mul_le_mul_of_nonneg_right hu1 (sq_nonneg X)
    linarith only [hrel,hh,mul_le_mul_of_nonneg_left hsquare hu]
  have hXY : X*Y ≤ Y := by nlinarith only [hX1,hY]
  have hXZ : X*Z ≤ Z := by nlinarith only [hX1,hZ]
  have htY : t*Y ≤ Y := by nlinarith only [ht1,hY]
  have htZ : t*Z ≤ Z := by nlinarith only [ht1,hZ]
  have htXsq : t*X^2 ≤ Y :=
    (mul_le_mul_of_nonneg_left hXsq ht).trans htX
  have hYcube : Y^3 ≤ Y := by
    calc
      Y^3 = Y^2*Y := by ring
      _ ≤ 1*Y := mul_le_mul_of_nonneg_right (hYsq.trans hY1) hY
      _ = Y := one_mul Y
  have huXsq : u*X^2 ≤ X^2 := mul_le_of_le_one_left (sq_nonneg X) hu1
  have huY : u*Y ≤ u*Z := mul_le_mul_of_nonneg_left hYZ hu
  have huXY : u*(X*Y) ≤ u*Z :=
    mul_le_mul_of_nonneg_left (hXY.trans hYZ) hu
  have hXdecomp : X^2 ≤ u*X^2+t := by
    have hb := mul_le_mul_of_nonneg_left hXsq1 ht
    have he : X^2 = u*X^2+t*X^2 := by rw [← add_mul,hut,one_mul]
    linarith only [hb,he]
  have hYdecomp : Y^2 ≤ 2*t := by
    have hb := mul_le_mul_of_nonneg_left (hYsq.trans hY1) ht
    have hc := mul_le_mul_of_nonneg_left hX1 ht
    have he : Y^2 = u*Y^2+t*Y^2 := by rw [← add_mul,hut,one_mul]
    linarith only [hb,hc,hrel,he]
  have hrad : 0 ≤ u*X^2+u*Z+t := by positivity
  have hscalar : 0 ≤ X^3+Y+X*Z := by positivity
  have hpart1 : u*(X+Y)^2 ≤ 2*(u*(X+Z)+t)*X := by
    have hb := mul_le_mul_of_nonneg_left hsquare hu
    have hc := mul_le_mul_of_nonneg_left hYZ (mul_nonneg hu hX0)
    have hd : 0 ≤ u*X*Z := by positivity
    linarith only [hb,hd,hrel]
  have hpart2 : u*(X+Y)^3 ≤ 4*X*(X^2+Y) := by
    have hb := mul_le_mul_of_nonneg_left hcube hu
    have hc := mul_le_mul_of_nonneg_right hu1 (pow_nonneg hX0 3)
    have hd := mul_le_mul_of_nonneg_right ht1 (mul_nonneg hX0 hY)
    have he : u*Y^3 = t*X*Y := by linarith only [congrArg (fun z : ℝ => z*Y) hrel]
    linarith only [hb,hc,hd,he]
  have hpart3 : (X+Y)^2 ≤ 6*(u*X^2+u*Z+t) := by
    have hb : 0 ≤ u*X^2 := by positivity
    have hc : 0 ≤ u*Z := by positivity
    linarith only [hsquare,hXdecomp,hYdecomp,hb,hc]
  have hpart4 : u*(X+Y)*(X^2+Y) ≤ 2*X*(u*X^2+u*Z+t) := by
    have hb := mul_le_mul_of_nonneg_left huY hX0
    have hc := mul_le_mul_of_nonneg_left huXY hX0
    have hd : 0 ≤ u*X^3 := by positivity
    have he : 0 ≤ t*X := by positivity
    linarith only [hb,hc,hrel,hd,he]
  have hpart5 : ell*(u*(X+Z)+t) ≤ 6*(u*X^2+u*Z+t) := by
    have hb := mul_le_mul_of_nonneg_right hellb (by positivity : 0 ≤ u*(X+Z)+t)
    have hc := mul_le_mul_of_nonneg_left hXZ hu
    have hd := mul_le_mul_of_nonneg_left hX1 ht
    have he : u*t*X ≤ t := by
      calc
        u*t*X = t*(u*X) := by ring
        _ ≤ t*1 := by
          gcongr
          calc
            u*X ≤ 1*1 := mul_le_mul hu1 hX1 hX0 (by norm_num)
            _ = 1 := by ring
        _ = t := mul_one t
    have hf := mul_le_mul_of_nonneg_left htZ hu
    have hg : t^2 ≤ t := by nlinarith only [ht,ht1]
    have hh : 0 ≤ u*X^2 := by positivity
    have hi : 0 ≤ u*Z := by positivity
    linarith only [hb,hc,hd,he,hf,hg,hh,hi]
  have hellsq : ell^2 ≤ 8*(X^2+t^2) := by
    have hb := pow_le_pow_left₀ hell0 hellb 2
    have hc : (X+t)^2 ≤ 2*(X^2+t^2) := by linarith only [sq_nonneg (X-t)]
    linarith only [hb,hc]
  have hpart6 : ell^2 ≤ 16*(u*X^2+u*Z+t) := by
    have hb : t^2 ≤ t := by nlinarith only [ht,ht1]
    have hc : 0 ≤ u*X^2 := by positivity
    have hd : 0 ≤ u*Z := by positivity
    linarith only [hellsq,hb,hXdecomp,hc,hd]
  have hpart7 : (X+Y)^3 ≤ 4*(X^3+Y+X*Z) := by
    have hb : 0 ≤ X*Z := by positivity
    linarith only [hcube,hYcube,hb]
  have hpart8 : ell*(X^2+Y) ≤ 6*(X^3+Y+X*Z) := by
    have hb := mul_le_mul_of_nonneg_right hellb (by positivity : 0 ≤ X^2+Y)
    have hc := mul_le_mul_of_nonneg_left hXsq1 hY
    have hd : 0 ≤ X*Z := by positivity
    have he : 0 ≤ X^3 := by positivity
    linarith only [hb,hXY,htXsq,htY,hd,he]
  have hxyb : (X+t)*(X+Y) ≤ X^2+3*Y := by
    linarith only [hXY,htX,htY]
  have hpart9 : ell*(X+Y)*(u*(X+Z)+t) ≤ 20*(X^3+Y+X*Z) := by
    have hb : ell*(X+Y)*(u*(X+Z)+t) ≤
        2*(X^2+3*Y)*(u*(X+Z)+t) := by
      calc
        _ ≤ 2*(X+t)*(X+Y)*(u*(X+Z)+t) := by gcongr
        _ ≤ _ := by
          have hm := mul_le_mul_of_nonneg_right hxyb
            (by positivity : 0 ≤ u*(X+Z)+t)
          linarith only [hm]
    have hc := mul_le_mul_of_nonneg_left hu1 (pow_nonneg hX0 3)
    have hd : u*X^2*Z ≤ X*Z := by
      calc
        _ ≤ 1*X*Z := by gcongr
        _ = X*Z := by ring
    have he : u*X*Y ≤ Y := by
      calc
        _ ≤ 1*1*Y := by gcongr
        _ = Y := by ring
    have hf : u*Y*Z ≤ Y := by
      calc
        _ ≤ 1*Y*1 := by gcongr
        _ = Y := by ring
    have hg : 0 ≤ X^3 := by positivity
    have hh : 0 ≤ X*Z := by positivity
    linarith only [hb,hc,hd,he,hf,htXsq,htY,hg,hh]
  have hpart10 : ell^2*(X+Y) ≤ 24*(X^3+Y+X*Z) := by
    have hb := mul_le_mul_of_nonneg_right hellsq (by positivity : 0 ≤ X+Y)
    have hc := mul_le_mul_of_nonneg_left hXsq1 hY
    have hd : t^2*X ≤ Y := by
      calc
        t^2*X = t*(t*X) := by ring
        _ ≤ 1*Y := mul_le_mul ht1 htX (by positivity) (by norm_num)
        _ = Y := one_mul Y
    have he : t^2*Y ≤ Y := by
      calc
        _ ≤ 1*Y := mul_le_mul_of_nonneg_right (pow_le_one₀ ht ht1) hY
        _ = Y := one_mul Y
    have hf : 0 ≤ X^3 := by positivity
    have hg : 0 ≤ X*Z := by positivity
    linarith only [hb,hc,hd,he,hf,hg]
  have hpart11 : ell*(X+Z) ≤ 6*(X^2+Z) := by
    have hb := mul_le_mul_of_nonneg_right hellb (by positivity : 0 ≤ X+Z)
    have hc : t*X ≤ Z := htX.trans hYZ
    linarith only [hb,hXZ,hc,htZ,sq_nonneg X]
  exact ⟨hpart1,hpart2,hpart3,hpart4,hpart5,hpart6,hpart7,hpart8,hpart9,hpart10,hpart11⟩

end CriticalCollapse.RrChainC
