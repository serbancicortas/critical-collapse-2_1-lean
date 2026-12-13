module

public import CriticalCollapse.Proofs.RiiEps.PairedBondi

@[expose] public section

namespace CriticalCollapse.RiiEps

private theorem first_strip_quadratic_weight {U W eta k : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 ≤ W) (hW1 : W ≤ 1)
    (heta : eta ≤ 1) (hk : k ≤ 1) :
    U^(-eta)*U^(-k)*(U^(-(1 : ℝ))+W*U^(-(7/2 : ℝ)))^2 ≤
      U^(-2-k-eta)+3*(W*U^(-(10 : ℝ))) := by
  have hpow (p q e : ℝ) (he : p+q=e) : U^p*U^q = U^e := by
    rw [← Real.rpow_add hU,he]
  have h0 : U^(-eta)*U^(-k)*U^(-(1 : ℝ))*U^(-(1 : ℝ)) = U^(-2-k-eta) := by
    rw [hpow _ _ _ rfl,hpow _ _ _ rfl,hpow _ _ (-2-k-eta) (by ring)]
  have h1 : U^(-eta)*U^(-k)*U^(-(1 : ℝ))*U^(-(7/2 : ℝ)) ≤ U^(-(10 : ℝ)) := by
    rw [hpow _ _ _ rfl,hpow _ _ _ rfl,hpow _ _ _ rfl]
    exact Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)
  have h2 : U^(-eta)*U^(-k)*U^(-(7/2 : ℝ))*U^(-(7/2 : ℝ)) ≤ U^(-(10 : ℝ)) := by
    rw [hpow _ _ _ rfl,hpow _ _ _ rfl,hpow _ _ _ rfl]
    exact Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)
  have hW2 : W^2 ≤ W := by nlinarith only [mul_nonneg hW (sub_nonneg.mpr hW1)]
  calc
    _ = U^(-2-k-eta)+2*W*(U^(-eta)*U^(-k)*U^(-(1 : ℝ))*U^(-(7/2 : ℝ)))+
        W^2*(U^(-eta)*U^(-k)*U^(-(7/2 : ℝ))*U^(-(7/2 : ℝ))) := by rw [← h0]; ring
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*W by positivity),
        mul_le_mul hW2 h2 (by positivity : 0 ≤ U^(-eta)*U^(-k)*U^(-(7/2 : ℝ))*U^(-(7/2) : ℝ)) hW]

/-- Graph node RIIE1-BD (RIIE1-CLOSE §6.2, L.2616–2621): the first gamma,
first and second gammabar, and first nphi Bondi derivative polynomials
have their printed paired estimates under the first-order primary rows.
The notation p,N denotes the radial scalar derivative and the incoming
null scalar derivative. The reciprocal radius difference is derived
from the two radius lower bounds and the paired radius error. -/
theorem first_strip_bondi_lower_differences
    {U W eta C eps L gE g rE r pE p bE b NE N : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 ≤ W) (hW1 : W ≤ 1)
    (heta : 0 ≤ eta) (heta1 : eta ≤ 1) (hC : 1 ≤ C)
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (hgE : |gE| ≤ C*U^(-(2 : ℝ))) (hg : |g| ≤ C*U^(-(2 : ℝ)))
    (hrE0 : U/C ≤ rE) (hr0 : U/C ≤ r)
    (hrE : |rE| ≤ C*U) (hr : |r| ≤ C*U)
    (hpE : |pE| ≤ C*(U^(-(1 : ℝ))+W*U^(-(7/2 : ℝ))))
    (hp : |p| ≤ C*(U^(-(1 : ℝ))+W*U^(-(7/2 : ℝ))))
    (hbE : |bE| ≤ C) (hb : |b| ≤ C)
    (hN : |N| ≤ C*U^(-(1 : ℝ)))
    (hdg : |gE-g| ≤ C*eps*U^(-eta)*U^(-(2 : ℝ)))
    (hdr : |rE-r| ≤ C*eps*U^(-eta)*U)
    (hdp : |pE-(1-eps)*p| ≤ C*eps*U^(-eta)*(U^(-(1 : ℝ))+W*U^(-(7/2 : ℝ))))
    (hdb : |bE-b| ≤ C*eps*U^(-eta))
    (hdN : |NE-(1-eps)*N| ≤ C*eps*U^(-eta)*U^(-(1 : ℝ))) :
    |gE*rE*pE^2-g*r*p^2| ≤ 18*C^4*eps*(U^(-3-eta)+W*U^(-(10 : ℝ))) ∧
    |(-L*gE*rE)-(-L*g*r)| ≤ 2 * |L| *C^2*eps*U^(-1-eta) ∧
    |(-L*(gE+gE*rE^2*pE^2))-(-L*(g+g*r^2*p^2))| ≤
      3 * |L| *(C+7*C^5)*eps*(U^(-2-eta)+W*U^(-(10 : ℝ))) ∧
    |(bE*pE*rE⁻¹/4-NE*rE⁻¹/2)-(1-eps)*(b*p*r⁻¹/4-N*r⁻¹/2)| ≤
      3*((2*C^3+C^5)/4+(C^2+C^4)/2)*eps*(U^(-2-eta)+W*U^(-(10 : ℝ))) := by
  let X := U^(-(1 : ℝ))
  let F := X+W*U^(-(7/2 : ℝ))
  let E := U^(-eta)
  have hC0 : 0 < C := by linarith
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hXF : X ≤ F := le_add_of_nonneg_right (by positivity)
  have hXX : X^2 ≤ F^2 := pow_le_pow_left₀ hX hXF 2
  have hE : 1 ≤ E := by
    dsimp [E]
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hU hU1 (neg_nonpos.mpr heta)
  have hE0 : 0 ≤ E := by linarith
  have hXe : X = U⁻¹ := Real.rpow_neg_one U
  have hX2 : U^(-(2 : ℝ)) = X^2 := by
    dsimp [X]
    rw [← Real.rpow_natCast,← Real.rpow_mul hU.le]
    norm_num
  rw [hX2] at hg hgE hdg
  have hQ1 : E*X*F^2 ≤ 3*(U^(-3-eta)+W*U^(-(10 : ℝ))) := by
    have h' := first_strip_quadratic_weight hU hU1 hW hW1 heta1 (show (1 : ℝ) ≤ 1 by norm_num)
    rw [show -2-(1:ℝ)-eta = -3-eta by ring] at h'
    change E*X*F^2 ≤ _ at h'
    nlinarith only [h',Real.rpow_nonneg hU.le (-3-eta)]
  have hQ0 : E*F^2 ≤ 3*(U^(-2-eta)+W*U^(-(10 : ℝ))) := by
    have h := first_strip_quadratic_weight hU hU1 hW hW1 heta1 (show (0 : ℝ) ≤ 1 by norm_num)
    simp only [neg_zero,Real.rpow_zero,mul_one,sub_zero] at h
    change E*F^2 ≤ _ at h
    nlinarith only [h,Real.rpow_nonneg hU.le (-2-eta)]
  have hpow (p q e : ℝ) (he : p+q=e) : U^p*U^q = U^e := by
    rw [← Real.rpow_add hU,he]
  have hEX : E*X = U^(-1-eta) := hpow _ _ _ (by ring)
  have hg1 := (paired_gamma_majorants (q := (0 : ℝ)) (qE := 0) he0 he1 hgE hg hrE hr
    hpE hp (show |(0 : ℝ)| ≤ 0 by simp) hdg hdr hdp
    (show |(0 : ℝ)-(1-eps)*0| ≤ 0 by simp)).1
  have hg1' : |gE*rE*pE^2-g*r*p^2| ≤ 6*C^4*eps*(E*X*F^2) := by
    refine hg1.trans ?_
    change (C*X^2)*(C*U)*((C*eps*E*F)*2*(C*F))+
      ((C*eps*E*X^2)*(C*U)+(C*X^2)*(C*eps*E*U))*(C*F)^2+
      2*eps*(C*X^2)*(C*U)*(C*F)^2 ≤ _
    have he : X^2*U = X := by rw [hXe]; field_simp
    have hexp : (C*X^2)*(C*U)*((C*eps*E*F)*2*(C*F))+
        ((C*eps*E*X^2)*(C*U)+(C*X^2)*(C*eps*E*U))*(C*F)^2+
        2*eps*(C*X^2)*(C*U)*(C*F)^2 =
        (4*C^4*eps*E+2*C^4*eps)*(X^2*U)*F^2 := by ring
    rw [hexp,he]
    nlinarith only [mul_le_mul_of_nonneg_left hE (show 0 ≤ 2*C^4*eps*X*F^2 by positivity)]
  have hbar := paired_gammabar_majorants (L := L) he0 he1 hgE hg hrE hr hpE hp hdg hdr hdp
  have hbar1 : |(-L*gE*rE)-(-L*g*r)| ≤ 2 * |L| *C^2*eps*U^(-1-eta) := by
    refine hbar.1.trans_eq ?_
    rw [← hEX]
    change |L| *((C*eps*E*X^2)*(C*U)+(C*X^2)*(C*eps*E*U)) = _
    rw [hXe]
    field_simp
    <;> ring
  have hbar2 : |(-L*(gE+gE*rE^2*pE^2))-(-L*(g+g*r^2*p^2))| ≤
      |L| *(C+7*C^5)*eps*(E*F^2) := by
    refine hbar.2.trans ?_
    change |L| *(C*eps*E*X^2+(C*X^2)*(C*U)^2*((C*eps*E*F)*2*(C*F))+
      ((C*eps*E*X^2)*(C*U)^2+(C*X^2)*(C*eps*E*U)*2*(C*U))*(C*F)^2+
      2*eps*(C*X^2)*(C*U)^2*(C*F)^2) ≤ _
    have he : (C*X^2)*(C*U)^2 = C^3 := by rw [hXe]; field_simp <;> ring
    have he' : (C*eps*E*X^2)*(C*U)^2+(C*X^2)*(C*eps*E*U)*2*(C*U) = 3*C^3*eps*E := by
      rw [hXe]
      field_simp
      <;> ring
    rw [show 2*eps*(C*X^2)*(C*U)^2*(C*F)^2 = 2*eps*((C*X^2)*(C*U)^2)*(C*F)^2 by ring]
    simp only [he,he']
    rw [show |L| * (C+7*C^5)*eps*(E*F^2) = |L| * ((C+7*C^5)*eps*(E*F^2)) by ring]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg L)
    nlinarith only [mul_le_mul_of_nonneg_left hXX (show 0 ≤ C*eps*E by positivity),
      mul_le_mul_of_nonneg_left hE (show 0 ≤ 2*eps*C^5*F^2 by positivity)]
  have hlower := div_pos hU hC0
  have hrr : 0 < r := hlower.trans_le hr0
  have hrrE : 0 < rE := hlower.trans_le hrE0
  have hInv (x : ℝ) (hx : U/C ≤ x) : |x⁻¹| ≤ C*X := by
    rw [abs_of_pos (inv_pos.mpr (hlower.trans_le hx)),hXe]
    have h := (inv_le_inv₀ (hlower.trans_le hx) hlower).mpr hx
    rw [inv_div,div_eq_mul_inv] at h
    exact h
  have hInvDiff : |rE⁻¹-r⁻¹| ≤ C^3*eps*E*X := by
    have he : rE⁻¹-r⁻¹ = (r-rE)*(rE⁻¹*r⁻¹) := by
      field_simp [hrr.ne',hrrE.ne']
      <;> ring
    rw [he,abs_mul,abs_mul,abs_sub_comm]
    calc
      _ ≤ (C*eps*E*U)*((C*X)*(C*X)) :=
        mul_le_mul hdr (mul_le_mul (hInv rE hrE0) (hInv r hr0) (abs_nonneg _) (by positivity))
          (by positivity) (by positivity)
      _ = _ := by rw [hXe]; field_simp <;> ring
  have hnull := paired_null_majorant he0 he1 hbE hb hp hN (hInv rE hrE0) (hInv r hr0)
    hdb hdp hdN hInvDiff
  have hnull' : |(bE*pE*rE⁻¹/4-NE*rE⁻¹/2)-(1-eps)*(b*p*r⁻¹/4-N*r⁻¹/2)| ≤ ((2*C^3+C^5)/4+(C^2+C^4)/2)*eps*(E*F^2) := by
    refine hnull.trans ?_
    change (C*(C*X)*(C*eps*E*F)+(C*F)*((C*eps*E)*(C*X)+C*(C^3*eps*E*X)))/4+
      ((C*X)*(C*eps*E*X)+(C*X)*(C^3*eps*E*X))/2 ≤ _
    have hXF' : X*F ≤ F^2 := by nlinarith only [mul_le_mul_of_nonneg_right hXF hF]
    nlinarith only [mul_le_mul_of_nonneg_left hXF' (show 0 ≤ (2*C^3+C^5)/4*eps*E by positivity),
      mul_le_mul_of_nonneg_left hXX (show 0 ≤ (C^2+C^4)/2*eps*E by positivity)]
  refine ⟨hg1'.trans ?_,hbar1,hbar2.trans ?_,hnull'.trans ?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_left hQ1 (show 0 ≤ 6*C^4*eps by positivity)]
  · nlinarith only [mul_le_mul_of_nonneg_left hQ0 (show 0 ≤ |L| *(C+7*C^5)*eps by positivity)]
  · nlinarith only [mul_le_mul_of_nonneg_left hQ0
      (show 0 ≤ ((2*C^3+C^5)/4+(C^2+C^4)/2)*eps by positivity)]

end CriticalCollapse.RiiEps
