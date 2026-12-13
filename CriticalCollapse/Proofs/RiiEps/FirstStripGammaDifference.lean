module

public import CriticalCollapse.Proofs.RiiEps.FirstStripMixedWeights
public import CriticalCollapse.Proofs.RiiEps.PairedBondi

@[expose] public section

namespace CriticalCollapse.RiiEps

/-- Graph node RIIE1-BD (review C-AQ/C-EXP): normalized primary
majorants bound the complete gamma second-derivative polynomial,
including its quartic, quadratic and mixed second-scalar terms. This
algebraic step does not postulate any second-order epsilon size estimate. -/
theorem gamma_second_normalized_majorant
    {eps C X U F Fl H Q Dq Z gE g rE r pE p qE q : ℝ}
    (heps : 0 ≤ eps) (heps1 : eps ≤ 1) (hC : 0 ≤ C)
    (hX : 0 ≤ X) (hU : 0 < U) (hUX : U*X = 1)
    (hF : 0 ≤ F) (hFl : 0 ≤ Fl) (hH : 1 ≤ H) (hQ : 0 ≤ Q)
    (hXF : X ≤ F) (hFFl : F ≤ Fl)
    (hquartic : F^3*H*Fl ≤ 12*Z)
    (hmixed : X*Fl*H*Q ≤ 14*Z) (hsharp : X*F*Dq ≤ 14*Z)
    (hgE : |gE| ≤ C*X^2) (hg : |g| ≤ C*X^2)
    (hrE : |rE| ≤ C*U) (hr : |r| ≤ C*U)
    (hpE : |pE| ≤ C*F) (hp : |p| ≤ C*F) (hq : |q| ≤ C*Q)
    (hdg : |gE-g| ≤ C*eps*H*X^2) (hdr : |rE-r| ≤ C*eps*H*U)
    (hdp : |pE-(1-eps)*p| ≤ C*eps*H*Fl)
    (hdq : |qE-(1-eps)*q| ≤ C*eps*Dq) :
    |gE*(rE^2*pE^4+pE^2+2*rE*pE*qE)-g*(r^2*p^4+p^2+2*r*p*q)| ≤
      (132*C^7+60*C^3+168*C^4)*eps*Z := by
  have hH0 : 0 ≤ H := by linarith
  have hF4 : F^4*H ≤ 12*Z := by
    have hh := mul_le_mul_of_nonneg_left hFFl (by positivity : 0 ≤ F^3*H)
    nlinarith only [hh,hquartic]
  have hF40 : F^4 ≤ 12*Z := by
    nlinarith only [hF4,mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ F^4)]
  have hX2F : X^2 ≤ F^2 := pow_le_pow_left₀ hX hXF 2
  have hq1 : X^2*F*Fl*H ≤ 12*Z := by
    have hh := mul_le_mul_of_nonneg_right hX2F (by positivity : 0 ≤ F*Fl*H)
    nlinarith only [hh,hquartic]
  have hq2 : X^2*F^2*H ≤ 12*Z := by
    have hh := mul_le_mul_of_nonneg_right hX2F (by positivity : 0 ≤ F^2*H)
    nlinarith only [hh,hF4]
  have hq3 : X^2*F^2 ≤ 12*Z := by
    have hh := mul_le_mul_of_nonneg_right hX2F (by positivity : 0 ≤ F^2)
    nlinarith only [hh,hF40]
  have hm1 : X*F*H*Q ≤ 14*Z := by
    have hh := mul_le_mul_of_nonneg_left hFFl (by positivity : 0 ≤ X*H*Q)
    nlinarith only [hh,hmixed]
  have hm2 : X*F*Q ≤ 14*Z := by
    have hh := mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ X*F*Q)
    nlinarith only [hh,hm1]
  have h7 : 4*(F^3*H*Fl)+3*(F^4*H)+4*F^4 ≤ 132*Z := by
    linarith only [hquartic,hF4,hF40]
  have h3 : 2*(X^2*F*Fl*H)+X^2*F^2*H+2*(X^2*F^2) ≤ 60*Z := by
    linarith only [hq1,hq2,hq3]
  have h4 : 2*(X*F*Dq)+2*(X*Fl*H*Q)+4*(X*F*H*Q)+4*(X*F*Q) ≤ 168*Z := by
    linarith only [hsharp,hmixed,hm1,hm2]
  have hraw := (paired_gamma_majorants heps heps1 hgE hg hrE hr hpE hp hq hdg hdr hdp hdq).2
  have hXeq : X = U⁻¹ := by
    apply (mul_left_cancel₀ hU.ne')
    rw [hUX,mul_inv_cancel₀ hU.ne']
  have hnorm :
      ((C*X^2)*(C*U)^2*((C*eps*H*Fl)*4*(C*F)^3)+
        ((C*eps*H*X^2)*(C*U)^2+(C*X^2)*(C*eps*H*U)*2*(C*U))*(C*F)^4+
        4*eps*(C*X^2)*(C*U)^2*(C*F)^4)+
      ((C*X^2)*((C*eps*H*Fl)*2*(C*F))+(C*eps*H*X^2)*(C*F)^2+
        2*eps*(C*X^2)*(C*F)^2)+
      2*((C*X^2)*(C*U)*(C*F)*(C*eps*Dq)+
        (C*Q)*((C*X^2)*(C*U)*(C*eps*H*Fl)+
          ((C*eps*H*X^2)*(C*U)+(C*X^2)*(C*eps*H*U))*(C*F))+
        2*eps*(C*X^2)*(C*U)*(C*F)*(C*Q)) =
      C^7*eps*(4*(F^3*H*Fl)+3*(F^4*H)+4*F^4)+
      C^3*eps*(2*(X^2*F*Fl*H)+X^2*F^2*H+2*(X^2*F^2))+
      C^4*eps*(2*(X*F*Dq)+2*(X*Fl*H*Q)+4*(X*F*H*Q)+4*(X*F*Q)) := by
    rw [hXeq]
    field_simp
    <;> ring
  rw [hnorm] at hraw
  have h7' := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ C^7*eps)
  have h3' := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ C^3*eps)
  have h4' := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ C^4*eps)
  exact hraw.trans (by nlinarith only [h7',h3',h4'])

/-- Graph node RIIE1-BD (source L.2616, i=2; review C-AQ/C-EXP):
the complete primary-difference expansion has the printed exponent ten.
Only the pure-U part of Delta2 carries the loss; its sharp outgoing
remainder is kept separate. The exact coefficient precedes epsilon and
the actual field values. This is a weighted analytic assembly, not a
replacement for the full unproved IIF/O2 graph contracts. -/
theorem first_strip_gamma_second_difference
    {n U W eta loss C eps gE g rE r pE p qE q : ℝ}
    (hn : 4 ≤ n) (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 < W) (hW1 : W ≤ 1)
    (hWU : W ≤ U^((3-1/(2*n))/(2*n)))
    (hloss : 0 ≤ loss) (hloss1 : loss ≤ (1/100 : ℝ)) (heta : loss ≤ eta)
    (hC : 0 ≤ C) (heps : 0 ≤ eps) (heps1 : eps ≤ 1)
    (hgE : |gE| ≤ C*U^(-(2 : ℝ))) (hg : |g| ≤ C*U^(-(2 : ℝ)))
    (hrE : |rE| ≤ C*U) (hr : |r| ≤ C*U)
    (hpE : |pE| ≤ C*(U^(-(1 : ℝ))+W^(n-1)*U^(-(1-1/(2*n))-5/2)))
    (hp : |p| ≤ C*(U^(-(1 : ℝ))+W^(n-1)*U^(-(1-1/(2*n))-5/2)))
    (hq : |q| ≤ C*(U^(-(2 : ℝ))+W*U^(-(13/2 : ℝ))))
    (hdg : |gE-g| ≤ C*eps*U^(-loss)*U^(-(2 : ℝ)))
    (hdr : |rE-r| ≤ C*eps*U^(-loss)*U)
    (hdp : |pE-(1-eps)*p| ≤ C*eps*U^(-loss)*
      (U^(-(1 : ℝ))+W^(-loss)*(W^(n-1)*U^(-(1-1/(2*n))-5/2))))
    (hdq : |qE-(1-eps)*q| ≤ C*eps*(U^(-2-loss)+W*U^(-(25/4 : ℝ)))) :
    |gE*(rE^2*pE^4+pE^2+2*rE*pE*qE)-g*(r^2*p^4+p^2+2*r*p*q)| ≤
      (132*C^7+60*C^3+168*C^4)*eps*(U^(-4-eta)+W*U^(-(10 : ℝ))) := by
  let X := U^(-(1 : ℝ))
  let Y := W^(n-1)*U^(-(1-1/(2*n))-5/2)
  let F := X+Y
  let Fl := X+W^(-loss)*Y
  let H := U^(-loss)
  let Q := U^(-(2 : ℝ))+W*U^(-(13/2 : ℝ))
  let Dq := U^(-2-loss)+W*U^(-(25/4 : ℝ))
  let Z := U^(-4-eta)+W*U^(-(10 : ℝ))
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hFl : 0 ≤ Fl := by dsimp [Fl]; positivity
  have hH : 1 ≤ H := by
    simpa [H] using Real.rpow_le_rpow_of_exponent_ge hU hU1 (neg_nonpos.mpr hloss)
  have hwl : 1 ≤ W^(-loss) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hW hW1 (neg_nonpos.mpr hloss)
  have hFFl : F ≤ Fl := by dsimp [F,Fl]; nlinarith [mul_le_mul_of_nonneg_right hwl hY]
  have hX2 : U^(-(2 : ℝ)) = X^2 := by
    dsimp [X]
    rw [← Real.rpow_natCast,← Real.rpow_mul hU.le]
    norm_num
  have hUX : U*X = 1 := by dsimp [X]; rw [Real.rpow_neg_one,mul_inv_cancel₀ hU.ne']
  have hweights := first_strip_mixed_majorants hn hU hU1 hW hW1 hWU hloss hloss1 heta
  have hquartic := (first_strip_quartic_majorants hn hU hU1 hW hW1 hWU hloss hloss1 heta).2
  apply gamma_second_normalized_majorant heps heps1 hC hX hU hUX hF hFl hH
    (by positivity)
    (le_add_of_nonneg_right hY) hFFl hquartic hweights.2 hweights.1
    (by simpa only [hX2] using hgE) (by simpa only [hX2] using hg)
    hrE hr hpE hp hq (by simpa only [hX2] using hdg) hdr hdp hdq

/-- Graph node RIIE1-BD (review C-AQ/C-EXP), fixed source width
coefficient version. The width coefficient is a standing parameter;
rescaling only the comparison variable absorbs it into C*Kw^(n+2),
chosen before epsilon and field values. No unit-coefficient source
width estimate is assumed. The printed exponent ten is unchanged. -/
theorem first_strip_gamma_second_difference_with_width
    {n U W eta loss C eps gE g rE r pE p qE q : ℝ}
    (Kw : ℝ) (hKw : 1 ≤ Kw) (hn : 4 ≤ n) (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 < W) (hW1 : W ≤ 1)
    (hWU : W ≤ Kw*U^((3-1/(2*n))/(2*n)))
    (hloss : 0 ≤ loss) (hloss1 : loss ≤ (1/100 : ℝ)) (heta : loss ≤ eta)
    (hC : 0 ≤ C) (heps : 0 ≤ eps) (heps1 : eps ≤ 1)
    (hgE : |gE| ≤ C*U^(-(2 : ℝ))) (hg : |g| ≤ C*U^(-(2 : ℝ)))
    (hrE : |rE| ≤ C*U) (hr : |r| ≤ C*U)
    (hpE : |pE| ≤ C*(U^(-(1 : ℝ))+W^(n-1)*U^(-(1-1/(2*n))-5/2)))
    (hp : |p| ≤ C*(U^(-(1 : ℝ))+W^(n-1)*U^(-(1-1/(2*n))-5/2)))
    (hq : |q| ≤ C*(U^(-(2 : ℝ))+W*U^(-(13/2 : ℝ))))
    (hdg : |gE-g| ≤ C*eps*U^(-loss)*U^(-(2 : ℝ)))
    (hdr : |rE-r| ≤ C*eps*U^(-loss)*U)
    (hdp : |pE-(1-eps)*p| ≤ C*eps*U^(-loss)*
      (U^(-(1 : ℝ))+W^(-loss)*(W^(n-1)*U^(-(1-1/(2*n))-5/2))))
    (hdq : |qE-(1-eps)*q| ≤ C*eps*(U^(-2-loss)+W*U^(-(25/4 : ℝ)))) :
    |gE*(rE^2*pE^4+pE^2+2*rE*pE*qE)-g*(r^2*p^4+p^2+2*r*p*q)| ≤
      (132*(C*Kw^(n+2))^7+60*(C*Kw^(n+2))^3+168*(C*Kw^(n+2))^4)*eps*(U^(-4-eta)+W*U^(-(10 : ℝ))) := by
  let S := Kw^(n+2)
  let C' := C*S
  let W0 := W/Kw
  have hKw0 : 0 < Kw := by linarith
  have hS : 1 ≤ S := by
    dsimp [S]
    exact Real.one_le_rpow hKw (by linarith)
  have hKwS : Kw ≤ S := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hKw (show (1 : ℝ) ≤ n+2 by linarith)
  have hYscale : Kw^(n-1) ≤ S :=
    Real.rpow_le_rpow_of_exponent_le hKw (by linarith)
  have hW0 : 0 < W0 := div_pos hW hKw0
  have hW0W : W0 ≤ W := by
    dsimp [W0]
    exact (div_le_iff₀ hKw0).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hKw hW.le])
  have hW01 : W0 ≤ 1 := hW0W.trans hW1
  have hWU0 : W0 ≤ U^((3-1/(2*n))/(2*n)) := by
    dsimp [W0]
    apply (div_le_iff₀ hKw0).mpr
    simpa only [mul_comm] using hWU
  have hWfactor : W = Kw*W0 := by dsimp [W0]; field_simp
  have hWscale : W ≤ S*W0 := by
    rw [hWfactor]
    exact mul_le_mul_of_nonneg_right hKwS hW0.le
  have hCC : C ≤ C' := by
    dsimp [C']
    nlinarith only [mul_le_mul_of_nonneg_left hS hC]
  have hC' : 0 ≤ C' := hC.trans hCC
  let Y := W^(n-1)*U^(-(1-1/(2*n))-5/2)
  let Y0 := W0^(n-1)*U^(-(1-1/(2*n))-5/2)
  have hY : Y ≤ S*Y0 := by
    have he : W^(n-1) = Kw^(n-1)*W0^(n-1) := by
      rw [hWfactor,Real.mul_rpow hKw0.le hW0.le]
    dsimp [Y,Y0]
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_right hYscale
      (by positivity : 0 ≤ W0^(n-1)*U^(-(1-1/(2*n))-5/2))]
  have hsum (x y z : ℝ) (hx : 0 ≤ x) (hyz : y ≤ S*z) :
      x+y ≤ S*(x+z) := by
    nlinarith only [hyz,mul_le_mul_of_nonneg_left hS hx]
  have hF : U^(-(1 : ℝ))+Y ≤ S*(U^(-(1 : ℝ))+Y0) :=
    hsum _ _ _ (by positivity) hY
  have hFl : U^(-(1 : ℝ))+W^(-loss)*Y ≤ S*(U^(-(1 : ℝ))+W0^(-loss)*Y0) := by
    have hlos := Real.rpow_le_rpow_of_nonpos hW0 hW0W (neg_nonpos.mpr hloss)
    have hh := mul_le_mul hlos hY (by dsimp [Y]; positivity) (by positivity : 0 ≤ W0^(-loss))
    apply hsum _ _ _ (by positivity)
    nlinarith only [hh]
  have htwo (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      x+W*y ≤ S*(x+W0*y) := by
    apply hsum _ _ _ hx
    nlinarith only [mul_le_mul_of_nonneg_right hWscale hy]
  have hres :
      |gE*(rE^2*pE^4+pE^2+2*rE*pE*qE)-g*(r^2*p^4+p^2+2*r*p*q)| ≤
        (132*C'^7+60*C'^3+168*C'^4)*eps*(U^(-4-eta)+W0*U^(-(10 : ℝ))) := by
    apply first_strip_gamma_second_difference hn hU hU1 hW0 hW01 hWU0
      hloss hloss1 heta hC' heps heps1
    · exact hgE.trans (mul_le_mul_of_nonneg_right hCC (by positivity))
    · exact hg.trans (mul_le_mul_of_nonneg_right hCC (by positivity))
    · exact hrE.trans (mul_le_mul_of_nonneg_right hCC hU.le)
    · exact hr.trans (mul_le_mul_of_nonneg_right hCC hU.le)
    · have hh := hpE.trans (mul_le_mul_of_nonneg_left hF hC)
      convert hh using 1 <;> dsimp [C'] <;> ring
    · have hh := hp.trans (mul_le_mul_of_nonneg_left hF hC)
      convert hh using 1 <;> dsimp [C'] <;> ring
    · have hh := hq.trans (mul_le_mul_of_nonneg_left
        (htwo (U^(-(2 : ℝ))) (U^(-(13/2 : ℝ))) (by positivity) (by positivity)) hC)
      convert hh using 1 <;> dsimp [C'] <;> ring
    · exact hdg.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC heps)
          (by positivity)) (by positivity))
    · exact hdr.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC heps)
          (by positivity)) hU.le)
    · have hh := hdp.trans (mul_le_mul_of_nonneg_left hFl (by positivity : 0 ≤ C*eps*U^(-loss)))
      convert hh using 1 <;> dsimp [C'] <;> ring
    · have hh := hdq.trans (mul_le_mul_of_nonneg_left
        (htwo (U^(-2-loss)) (U^(-(25/4 : ℝ))) (by positivity) (by positivity))
        (mul_nonneg hC heps))
      convert hh using 1 <;> dsimp [C'] <;> ring
  change _ ≤ (132*C'^7+60*C'^3+168*C'^4)*eps*(U^(-4-eta)+W*U^(-(10 : ℝ)))
  exact hres.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hW0W (by positivity))) (by positivity))

end CriticalCollapse.RiiEps
