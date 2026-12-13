module

public import CriticalCollapse.Proofs.MiscBGA.BackgroundRelative

@[expose] public section
namespace CriticalCollapse.MiscBGA
open Set

/-- Exact leading term for Graph node BG-CEPS-B1P. This is the Garfinkle Raychaudhuri expression at positive
absolute coordinates U=|u| and v=|v|, including the centre v=U. -/
theorem bgCepsB1p_garfinkleValue {U v c : ℝ} (hU : 0 < U) (hv : 0 < v) :
    ((U-v)/2)*(c/(Real.sqrt (U*v)+v))^2/(1/2)=
      (c^2/v)*((1-Real.sqrt (v/U))/(1+Real.sqrt (v/U))) := by
  let s := Real.sqrt (v/U)
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hv hU)
  have hsq : s^2=v/U := Real.sq_sqrt (div_nonneg hv.le hU.le)
  have hvrel : v=U*s^2 := by rw [hsq]; field_simp
  have hUs : (U*s)^2=U*v := by rw [mul_pow,hsq]; field_simp
  have hsqrt : Real.sqrt (U*v)=U*s := by
    have hz := Real.sq_sqrt (mul_nonneg hU.le hv.le)
    have hp := Real.sqrt_nonneg (U*v)
    nlinarith [mul_pos hU hs]
  change _=(c^2/v)*((1-s)/(1+s))
  rw [hsqrt,show U*s+v=U*s*(1+s) by rw [hvrel]; ring,hvrel]
  have hsp : 0 < 1+s := by linarith
  field_simp
  ring

/-- Source estimate assembly for Graph node BG-CEPS-B1P
. The three absolute Region I error monomials give
the exact relative d_v log gamma formula, including the centre. The common
coefficient D is fixed before U,v and the fields. This analytic adapter does
not replace the full Region I and BG-STRIP predecessor contracts. -/
theorem bgCepsB1p_from_sourceErrors {K d C c : ℝ}
    (hK : 0 < K) (hd : 0 ≤ d) (hC : 0 ≤ C) (hc : c ≠ 0) :
    ∃ D > 0, ∀ U v r rV phiV dlog : ℝ,
      0 < U → U ≤ 1 → 0 < v → v ≤ U → K*U^(d+2) ≤ v →
      D*U^(2-d*(d+1)) ≤ 1/4 →
      0 ≤ r → r ≤ U-v →
      |r-(U-v)/2| ≤ C*r^3*(U/v)^d →
      |rV-1/2| ≤ C*r^2*(U/v)^d →
      |phiV-c/(Real.sqrt (U*v)+v)| ≤
        C*(U^(d+1)*v^(-d)+U^(1+(d+1)/2-d*(d+1))) →
      dlog=r*phiV^2/rV →
      ∃ e : ℝ, dlog=(c^2/v)*((1-Real.sqrt (v/U))/(1+Real.sqrt (v/U)))*(1+e) ∧
        |e| ≤ 16*D*U^(2-d*(d+1)) := by
  let A := 2*C*K^(-d)
  let B := (2*C/|c|)*(K^(-d)+1)
  let D := A+B+1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 < D := by dsimp [D]; linarith
  refine ⟨D,hD,?_⟩
  intro U v r rV phiV dlog hU hU1 hv hvU hstrip hsmall hr hrU herr hrV hp hRay
  let P := U^(2-d*(d+1))
  have hP : 0 ≤ P := by dsimp [P]; positivity
  let m := K^(-d)*P
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hru : r ≤ U := by linarith
  have hmono : r^2*(U/v)^d ≤ m := by
    exact (mul_le_mul_of_nonneg_right (by nlinarith : r^2 ≤ U^2) (by positivity)).trans
      (bgCepsB1p_stripMonomial hU hv hK hd hstrip)
  have hrerr : |r-(U-v)/2| ≤ (C*m)*r := by
    have hh := mul_le_mul_of_nonneg_left hmono (mul_nonneg hC hr)
    calc
      _ ≤ C*r^3*(U/v)^d := herr
      _ = (C*r)*(r^2*(U/v)^d) := by ring
      _ ≤ (C*r)*m := hh
      _ = _ := by ring
  obtain ⟨a2,hreq,ha2⟩ := bgCepsB1p_radiusRelative hr (by linarith) (by linarith)
    (mul_nonneg hC hm) hrerr
  let pG := c/(Real.sqrt (U*v)+v)
  have hden : 0 < Real.sqrt (U*v)+v := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hv
  have hpG : pG ≠ 0 := div_ne_zero hc hden.ne'
  let a1 := phiV/pG-1
  have ha1 : |a1| ≤ B*P := bgCepsB1p_scalarRelative hU hU1 hv hvU hK hd hC hc hstrip hp
  have hphi : phiV=pG*(1+a1) := by dsimp [a1]; field_simp; ring
  let a3 := 2*(rV-1/2)
  have ha3 : |a3| ≤ A*P := by
    dsimp only [a3,A]
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hb := mul_le_mul_of_nonneg_left hmono hC
    nlinarith [hrV]
  have hrveq : rV=(1/2)*(1+a3) := by dsimp [a3]; ring
  have hAD : A ≤ D := by dsimp [D]; linarith
  have hBD : B ≤ D := by dsimp [D]; linarith
  have ha2' : |a2| ≤ D*P := by
    have he : 2*(C*m)=A*P := by dsimp [m,A]; ring
    rw [he] at ha2
    exact ha2.trans (mul_le_mul_of_nonneg_right hAD hP)
  have hfactor := bgCepsB1p_relativeFactor (mul_nonneg hD.le hP) hsmall
    (ha1.trans (mul_le_mul_of_nonneg_right hBD hP)) ha2'
    (ha3.trans (mul_le_mul_of_nonneg_right hAD hP))
  let e := (1+a2)*(1+a1)^2/(1+a3)-1
  refine ⟨e,?_,?_⟩
  · have hdec := bgCepsB1p_decomposition hRay hreq hphi hrveq
    rw [bgCepsB1p_garfinkleValue hU hv] at hdec
    convert hdec using 1
    dsimp only [e]
    ring
  · simpa only [e,P,mul_assoc] using hfactor

/-- Uniform source estimate adapter for Graph node BG-CEPS-B1P
: both the cutoff and relative-error constant precede
all evaluation points and fields. The remaining graph obligation is to
instantiate the absolute estimates from the full Region I and background
identification inputs, rather than to assume this relative conclusion. -/
theorem bgCepsB1p_uniformSourceErrors {K d C c : ℝ}
    (hK : 0 < K) (hd : 0 ≤ d) (hd1 : d < 1) (hC : 0 ≤ C) (hc : c ≠ 0) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∃ M > 0, ∀ U v r rV phiV dlog : ℝ,
      0 < U → U ≤ U0 → 0 < v → v ≤ U → K*U^(d+2) ≤ v →
      0 ≤ r → r ≤ U-v →
      |r-(U-v)/2| ≤ C*r^3*(U/v)^d →
      |rV-1/2| ≤ C*r^2*(U/v)^d →
      |phiV-c/(Real.sqrt (U*v)+v)| ≤
        C*(U^(d+1)*v^(-d)+U^(1+(d+1)/2-d*(d+1))) →
      dlog=r*phiV^2/rV →
      ∃ e : ℝ, dlog=(c^2/v)*((1-Real.sqrt (v/U))/(1+Real.sqrt (v/U)))*(1+e) ∧
        |e| ≤ M*U^(2-d*(d+1)) := by
  obtain ⟨D,hD,H⟩ := bgCepsB1p_from_sourceErrors hK hd hC hc
  have hp : 0 < 2-d*(d+1) := by nlinarith
  obtain ⟨U0,hU0,hU01,hsmall⟩ := bgCepsB1p_uniformCutoff hD hp
  refine ⟨U0,hU0,hU01,16*D,by positivity,?_⟩
  intro U v r rV phiV dlog hU hUU hv hvU hstrip hr hrU herr hrV hphi hRay
  exact H U v r rV phiV dlog hU (hUU.trans hU01) hv hvU hstrip
    (hsmall U hU hUU) hr hrU herr hrV hphi hRay

end CriticalCollapse.MiscBGA
