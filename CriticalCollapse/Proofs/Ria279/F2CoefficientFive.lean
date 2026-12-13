module

public import CriticalCollapse.Proofs.Ria279.C2CoefficientBounds

@[expose] public section
namespace CriticalCollapse.Ria279

/-- Graph node RIB-F2, quotient part of (2.4.2)
(RI-GAPS-B L228–240): the cubic radius-error weight removes every
negative radius power in the second quotient derivative. -/
theorem ribF2_quotient_bound {R RG U V X C CR e p rvv : ℝ}
    (hR : 0 < R) (hRG : 0 < RG) (hRGlo : 2*R/3 ≤ RG)
    (hV : 0 < V) (hVU : V ≤ U) (hX : 0 ≤ X) (hC : 0 ≤ C) (hCR : 0 ≤ CR)
    (he : |e| ≤ C*R^3*X) (hp : |p| ≤ C*R^2*X)
    (hrvv : |rvv| ≤ CR*R*X*U/V) :
    |rvv/(2*RG)-p/(2*RG^2)+e/(4*RG^3)| ≤ (CR+2*C)*X*U/V := by
  have hU : 0 < U := hV.trans_le hVU
  have hx : 1 ≤ U/V := (one_le_div hV).2 hVU
  have h1 : |rvv/(2*RG)| ≤ (3/4)*CR*X*U/V := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*RG)]
    apply (div_le_iff₀ (by positivity : 0 < 2*RG)).2
    have hm := mul_le_mul_of_nonneg_left hRGlo
      (show 0 ≤ (3/2)*CR*X*U/V by positivity)
    simp only [div_eq_mul_inv] at hrvv hm ⊢
    nlinarith only [hrvv,hm]
  have h2 : |p/(2*RG^2)| ≤ (9/8)*C*X := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*RG^2)]
    apply (div_le_iff₀ (by positivity : 0 < 2*RG^2)).2
    have hm := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (show 0 ≤ 2*R/3 by positivity) hRGlo 2)
      (show 0 ≤ (9/4)*C*X by positivity)
    nlinarith only [hp,hm]
  have h3 : |e/(4*RG^3)| ≤ (27/32)*C*X := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 4*RG^3)]
    apply (div_le_iff₀ (by positivity : 0 < 4*RG^3)).2
    have hm := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (show 0 ≤ 2*R/3 by positivity) hRGlo 3)
      (show 0 ≤ (27/8)*C*X by positivity)
    nlinarith only [he,hm]
  have hh := abs_add_le (rvv/(2*RG)-p/(2*RG^2)) (e/(4*RG^3))
  have hi := abs_sub (rvv/(2*RG)) (p/(2*RG^2))
  have hm := mul_le_mul_of_nonneg_left hx (show 0 ≤ C*X by positivity)
  have hn : 0 ≤ CR*X*U/V := by positivity
  apply (hh.trans (add_le_add (hi.trans (add_le_add h1 h2)) h3)).trans
  simp only [div_eq_mul_inv] at hm hn ⊢
  ring_nf at hm hn ⊢
  have hCX : 0 ≤ C*X := mul_nonneg hC hX
  nlinarith only [hm,hn,hCX]


/-- Graph node RIB-F2, differentiated radius wave equation
(RI-GAPS-B L228–241): crude lapse bounds control the second incoming
coefficient derivative with no B15 input. -/
theorem ribF2_waveCoefficient_bound {R U V X C CO Λ Ω Ωv pv : ℝ}
    (hR : 0 ≤ R) (hV : 0 < V) (hVU : V ≤ U) (hRU : R ≤ U)
    (hX : 0 ≤ X) (hC : 0 ≤ C) (hCO : 0 ≤ CO)
    (hΩ : |Ω| ≤ C*X) (hΩv : |Ωv| ≤ CO*X/V) (hp : |pv| ≤ 3/4) :
    |(Λ/2)*(R*Ωv+Ω*pv)| ≤ (|Λ|/2)*(CO+3*C/4)*X*U/V := by
  have hU : 0 < U := hV.trans_le hVU
  have hx : 1 ≤ U/V := (one_le_div hV).2 hVU
  have h1 : |R*Ωv| ≤ CO*X*U/V := by
    rw [abs_mul,abs_of_nonneg hR]
    calc
      _ ≤ R*(CO*X/V) := mul_le_mul_of_nonneg_left hΩv hR
      _ ≤ U*(CO*X/V) := by gcongr
      _ = _ := by ring
  have h2 : |Ω*pv| ≤ (3*C/4)*X*U/V := by
    rw [abs_mul]
    have hmul := mul_le_mul hΩ hp (abs_nonneg _) (mul_nonneg hC hX)
    have hm := mul_le_mul_of_nonneg_left hx (show 0 ≤ (3*C/4)*X by positivity)
    simp only [div_eq_mul_inv] at hm hmul ⊢
    nlinarith only [hm,hmul]
  rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hh := (abs_add_le (R*Ωv) (Ω*pv)).trans (add_le_add h1 h2)
  have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ |Λ|/2 by positivity)
  convert hm using 1; ring

end CriticalCollapse.Ria279
