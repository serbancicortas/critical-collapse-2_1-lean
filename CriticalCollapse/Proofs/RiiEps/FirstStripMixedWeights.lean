module

public import CriticalCollapse.Proofs.RiiEps.FirstStripQuartic

@[expose] public section

namespace CriticalCollapse.RiiEps

/-- Graph node RIIE1-BD (review C-EXP): extract exactly one outgoing
coordinate factor from a monomial. The cost condition preserves the
printed exponent ten rather than replacing it by thirteen. -/
theorem first_strip_absorb_monomial {U W beta k b : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 < W)
    (hWU : W ≤ U^beta) (hk : 1 ≤ k) (hcost : b-(k-1)*beta ≤ 10) :
    W^k*U^(-b) ≤ W*U^(-(10 : ℝ)) := by
  have he : W^k = W*W^(k-1) := by
    calc
      W^k = W^((1 : ℝ)+(k-1)) := by congr 1; ring
      _ = W^(1 : ℝ)*W^(k-1) := Real.rpow_add hW _ _
      _ = _ := by rw [Real.rpow_one]
  calc
    _ = W*(W^(k-1)*U^(-b)) := by rw [he]; ring
    _ ≤ W*((U^beta)^(k-1)*U^(-b)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hW.le hWU (sub_nonneg.mpr hk)) (by positivity)) hW.le
    _ = W*U^(beta*(k-1)-b) := by
      rw [← Real.rpow_mul hU.le,← Real.rpow_add hU]
      simp only [sub_eq_add_neg]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)) hW.le

/-- Graph node RIIE1-BD (review C-EXP): the background second-scalar
remainder times a first-scalar difference fits exponent ten, including
both U and outgoing-coordinate losses. The strict 13/64 margin pays
for these losses before any cone or epsilon is chosen. -/
theorem first_strip_background_product {n U W loss : ℝ}
    (hn : 4 ≤ n) (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 < W)
    (hWU : W ≤ U^((3-1/(2*n))/(2*n)))
    (hloss : 0 ≤ loss) (hloss1 : loss ≤ (1/100 : ℝ)) :
    W*U^(-(15/2 : ℝ))*U^(-loss)*
      (U^(-(1 : ℝ))+W^(-loss)*(W^(n-1)*U^(-(1-1/(2*n))-5/2))) ≤
      2*(W*U^(-(10 : ℝ))) := by
  let beta := (3-1/(2*n))/(2*n)
  let a := 1-1/(2*n)
  have hn0 : 0 < n := by linarith
  have hbeta : beta ≤ 1 := by
    dsimp [beta]
    apply (div_le_iff₀ (by positivity : 0 < 2*n)).mpr
    have hi : 0 < 1/(2*n) := by positivity
    linarith
  have hmargin : (13/64 : ℝ) ≤ (n-1)*beta-a := by
    have hh := (first_strip_product_margins hn).1
    dsimp only [beta,a]
    convert hh using 1 <;> ring
  have hcost : a+10+loss-((n-loss)-1)*beta ≤ 10 := by
    have hh := mul_le_mul_of_nonneg_left hbeta hloss
    nlinarith only [hh,hmargin,hloss1]
  have hm := first_strip_absorb_monomial hU hU1 hW hWU
    (show 1 ≤ n-loss by linarith) hcost
  have hfree : W*U^(-(15/2 : ℝ))*U^(-loss)*U^(-(1 : ℝ)) ≤
      W*U^(-(10 : ℝ)) := by
    rw [mul_assoc W,← Real.rpow_add hU,mul_assoc W,← Real.rpow_add hU]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)) hW.le
  have hmixed : W*U^(-(15/2 : ℝ))*U^(-loss)*
      (W^(-loss)*(W^(n-1)*U^(-a-5/2))) = W^(n-loss)*U^(-(a+10+loss)) := by
    calc
      _ = (W*W^(-loss)*W^(n-1))*(U^(-(15/2 : ℝ))*U^(-loss)*U^(-a-5/2)) := by ring
      _ = (W^(1 : ℝ)*W^(-loss)*W^(n-1))*(U^(-(15/2 : ℝ))*U^(-loss)*U^(-a-5/2)) := by
        rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add hW,← Real.rpow_add hW,
          ← Real.rpow_add hU,← Real.rpow_add hU]
        congr 1 <;> congr 1 <;> ring
  change W*U^(-(15/2 : ℝ))*U^(-loss)*(U^(-(1 : ℝ))+
    W^(-loss)*(W^(n-1)*U^(-a-5/2))) ≤ _
  rw [mul_add,hmixed]
  linarith only [hfree,hm]

/-- Graph node RIIE1-BD (review C-AQ/C-EXP): all non-quartic
mixed primary terms in the gamma second derivative have explicit printed
majorants. In particular the sharp Delta2 remainder and background Theta
product retain exponent ten with the same loss placement. -/
theorem first_strip_mixed_majorants {n U W eta loss : ℝ}
    (hn : 4 ≤ n) (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 < W) (hW1 : W ≤ 1)
    (hWU : W ≤ U^((3-1/(2*n))/(2*n)))
    (hloss : 0 ≤ loss) (hloss1 : loss ≤ (1/100 : ℝ)) (heta : loss ≤ eta) :
    let X := U^(-(1 : ℝ))
    let Y := W^(n-1)*U^(-(1-1/(2*n))-5/2)
    let F := X+Y
    let Fl := X+W^(-loss)*Y
    let Z := U^(-4-eta)+W*U^(-(10 : ℝ))
    X*F*(U^(-2-loss)+W*U^(-(25/4 : ℝ))) ≤ 14*Z ∧
    X*Fl*U^(-loss)*(U^(-(2 : ℝ))+W*U^(-(13/2 : ℝ))) ≤ 14*Z := by
  let X := U^(-(1 : ℝ))
  let Y := W^(n-1)*U^(-(1-1/(2*n))-5/2)
  let F := X+Y
  let Fl := X+W^(-loss)*Y
  let Z := U^(-4-eta)+W*U^(-(10 : ℝ))
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hFl : 0 ≤ Fl := by dsimp [Fl]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hwl : 1 ≤ W^(-loss) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hW hW1 (neg_nonpos.mpr hloss)
  have hXF : X ≤ F := le_add_of_nonneg_right hY
  have hFFl : F ≤ Fl := by dsimp [F,Fl]; nlinarith only [mul_le_mul_of_nonneg_right hwl hY]
  have hX2 : U^(-(2 : ℝ)) = X^2 := by
    dsimp [X]
    rw [← Real.rpow_natCast,← Real.rpow_mul hU.le]
    norm_num
  have hquartic : F^3*U^(-loss)*Fl ≤ 12*Z :=
    (first_strip_quartic_majorants hn hU hU1 hW hW1 hWU hloss hloss1 heta).2
  have hxxx : X^3 ≤ F^3 := pow_le_pow_left₀ hX hXF 3
  have hpure : X*Fl*U^(-loss)*U^(-(2 : ℝ)) ≤ 12*Z := by
    rw [hX2]
    have hh := mul_le_mul_of_nonneg_right hxxx (mul_nonneg hFl (by positivity : 0 ≤ U^(-loss)))
    have he : X*Fl*U^(-loss)*X^2 = X^3*(Fl*U^(-loss)) := by ring
    rw [he]
    exact hh.trans (by nlinarith only [hquartic])
  have hbg := first_strip_background_product hn hU hU1 hW hWU hloss hloss1
  have hbg' : X*Fl*U^(-loss)*(W*U^(-(13/2 : ℝ))) ≤ 2*Z := by
    have he : X*Fl*U^(-loss)*(W*U^(-(13/2 : ℝ))) =
        W*U^(-(15/2 : ℝ))*U^(-loss)*Fl := by
      dsimp [X]
      rw [show U^(-(15/2 : ℝ)) = U^(-(1 : ℝ))*U^(-(13/2 : ℝ)) by
        rw [← Real.rpow_add hU]; norm_num]
      ring
    rw [he]
    exact hbg.trans (by dsimp [Z]; nlinarith [Real.rpow_nonneg hU.le (-4-eta)])
  have hsharp : X*F*(W*U^(-(25/4 : ℝ))) ≤ 2*Z := by
    have hsize : F ≤ 2*U^(-(5/2 : ℝ)) := by
      have hh := first_strip_scalar_size hn hU hU1 hW (by norm_num : (0 : ℝ) ≤ 1) hWU
        (show |F| ≤ 1*(U^(-(1 : ℝ))+W^(n-1)*U^(-(1-1/(2*n))-5/2)) by
          rw [abs_of_nonneg hF]; simp only [one_mul]; exact le_rfl)
      simpa only [mul_one,abs_of_nonneg hF] using hh
    have hh := mul_le_mul_of_nonneg_left hsize
      (by positivity : 0 ≤ X*(W*U^(-(25/4 : ℝ))))
    have he : X*(W*U^(-(25/4 : ℝ)))*(2*U^(-(5/2 : ℝ))) = 2*W*U^(-(39/4 : ℝ)) := by
      dsimp [X]
      rw [show U^(-(39/4 : ℝ)) = U^(-(1 : ℝ))*U^(-(25/4 : ℝ))*U^(-(5/2 : ℝ)) by
        rw [← Real.rpow_add hU,← Real.rpow_add hU]; norm_num]
      ring
    rw [he] at hh
    have hpow : U^(-(39/4 : ℝ)) ≤ U^(-(10 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hU hU1 (by norm_num)
    calc
      _ ≤ 2*W*U^(-(39/4 : ℝ)) := by nlinarith only [hh]
      _ ≤ 2*W*U^(-(10 : ℝ)) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ 2*Z := by dsimp [Z]; nlinarith [Real.rpow_nonneg hU.le (-4-eta)]
  constructor
  · have hpure' : X*F*U^(-2-loss) ≤ 12*Z := by
      have he : U^(-2-loss) = U^(-loss)*U^(-(2 : ℝ)) := by
        rw [← Real.rpow_add hU]
        congr 1
        ring
      rw [he]
      have hh := mul_le_mul_of_nonneg_left hFFl
        (by positivity : 0 ≤ X*U^(-loss)*U^(-(2 : ℝ)))
      exact (show X*F*(U^(-loss)*U^(-(2 : ℝ))) ≤
        X*Fl*U^(-loss)*U^(-(2 : ℝ)) by nlinarith only [hh]).trans hpure
    nlinarith only [hpure',hsharp]
  · nlinarith only [hpure,hbg']

end CriticalCollapse.RiiEps
