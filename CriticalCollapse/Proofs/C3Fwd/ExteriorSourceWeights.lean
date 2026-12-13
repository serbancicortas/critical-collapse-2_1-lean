module

public import CriticalCollapse.Proofs.C3Fwd.ExteriorTraceCalculus

@[expose] public section
namespace CriticalCollapse.C3Fwd

-- Product expansion of the second commuted source.
section
open Set B0.Hyp51

/-- Graph node H4-EXT (H4-CHECK L237–240): the second commuted
source is the six-term product expression obtained by differentiating
Q twice. C3 scalar and C4 radius suffice; the mixed scalar rows stop
at order two. -/
theorem h4Ext_source_second_products {Q : Rectangle} {Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ Q.domain Ω r φ)
    (hr : ∀ p ∈ Q.domain, 0 < r p) {p : ℝ × ℝ} (hp : p ∈ Q.domain) :
    let z := (Real.sqrt (r p))⁻¹
    let r1 := v Q 1 r p
    let r2 := v Q 2 r p
    let r3 := v Q 3 r p
    let pu := partialU Q.domain φ p
    let puv := v Q 1 (partialU Q.domain φ) p
    let puvv := v Q 2 (partialU Q.domain φ) p
    v Q 2 (fun q => partialV Q.domain r q*partialU Q.domain φ q/(2*Real.sqrt (r q))) p =
      (1/2:ℝ)*r3*pu*z+r2*puv*z+(1/2:ℝ)*r1*puvv*z-
        (3/4:ℝ)*r1*r2*pu*z^3-(1/2:ℝ)*r1^2*puv*z^3+(3/8:ℝ)*r1^3*pu*z^5 := by
  have hi := inputs_of_solution hsol hr
  have hr3 : ContDiffOn ℝ 3 r Q.domain := hi.r_regular.of_le (by norm_num)
  have hrv : ContDiffOn ℝ 2 (partialV Q.domain r) Q.domain := Calc.contDiffOn_partialV Q.unique hr3
  have hpu : ContDiffOn ℝ 2 (partialU Q.domain φ) Q.domain :=
    Calc.contDiffOn_partialU Q.unique hi.phi_regular
  have hz : ContDiffOn ℝ 2 (fun q => (Real.sqrt (r q))⁻¹) Q.domain :=
    Trans.h4c_root_cd (hr3.of_le (by norm_num)) hr
  have hj := v2_scale (1/2:ℝ)
    (v2_mul (v2_mul (v2_frozen Q hrv) (v2_frozen Q hpu)) (v2_frozen Q hz))
  have hreg : ContDiffOn ℝ 2
      (fun q => (1/2:ℝ)*(partialV Q.domain r q*partialU Q.domain φ q*(Real.sqrt (r q))⁻¹)) Q.domain :=
    contDiffOn_const.mul ((hrv.mul hpu).mul hz)
  have he := (v2_eq Q hreg hj).2 hp
  have hprod : EqOn (fun q => partialV Q.domain r q*partialU Q.domain φ q/(2*Real.sqrt (r q)))
      (fun q => (1/2:ℝ)*(partialV Q.domain r q*partialU Q.domain φ q*(Real.sqrt (r q))⁻¹)) Q.domain := by
    intro q _
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have heq := Calc.iterate_partialV_congr 2 hprod hp
  change v Q 2 (fun q => partialV Q.domain r q*partialU Q.domain φ q/(2*Real.sqrt (r q))) p =
    v Q 2 (fun q => (1/2:ℝ)*(partialV Q.domain r q*partialU Q.domain φ q*(Real.sqrt (r q))⁻¹)) p at heq
  dsimp only
  rw [heq,he]
  dsimp only
  have hz1 := Trans.h4c_root1 Q.unique (hr3.of_le (by norm_num)) hr hp
  have hz2 := Trans.h4c_root2 Q.unique (hr3.of_le (by norm_num)) hr hp
  change v Q 1 (fun q => (Real.sqrt (r q))⁻¹) p = _ at hz1
  change v Q 2 (fun q => (Real.sqrt (r q))⁻¹) p = _ at hz2
  rw [hz1,hz2]
  simp only [v,Function.iterate_succ_apply',Function.iterate_zero,id_eq]
  ring
end

-- Bounds for the second commuted source.
section
open Set B0.Hyp51

private theorem secondSourceFactor_0 {U w C r3 pu z : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hr3 : |r3| ≤ C*U^(3*w+1))
    (hpu : |pu| ≤ C*U^((-1:ℝ)))
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    : |(1/2:ℝ)*r3*pu*z| ≤ (1/2:ℝ)*C^9*U^(3*w-1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(3*w-1/2) = U^(3*w+1)*U^((-1:ℝ))*U^((-1/2:ℝ)) := by
    conv_lhs => rw [show 3*w-1/2 = (3*w+1)+((-1:ℝ))+((-1/2:ℝ)) by ring]
    simp only [Real.rpow_add hU]
  calc |(1/2:ℝ)*r3*pu*z| = (1/2:ℝ) * |r3| * |pu| * |z| := by simp only [abs_mul]; norm_num
       _ ≤ (1/2:ℝ)*(C*U^(3*w+1))*(C*U^((-1:ℝ)))*(C*U^((-1/2:ℝ))) := by gcongr
       _ = (1/2:ℝ)*C^3*U^(3*w-1/2) := by rw [he]; ring
       _ ≤ _ := by gcongr; norm_num

private theorem secondSourceFactor_1 {U w C r2 puv z : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hr2 : |r2| ≤ C*U^(2*w+1))
    (hpuv : |puv| ≤ C*U^(w-1))
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    : |(1:ℝ)*r2*puv*z| ≤ (1:ℝ)*C^9*U^(3*w-1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(3*w-1/2) = U^(2*w+1)*U^(w-1)*U^((-1/2:ℝ)) := by
    conv_lhs => rw [show 3*w-1/2 = (2*w+1)+(w-1)+((-1/2:ℝ)) by ring]
    simp only [Real.rpow_add hU]
  calc |(1:ℝ)*r2*puv*z| = (1:ℝ) * |r2| * |puv| * |z| := by simp only [abs_mul]; norm_num
       _ ≤ (1:ℝ)*(C*U^(2*w+1))*(C*U^(w-1))*(C*U^((-1/2:ℝ))) := by gcongr
       _ = (1:ℝ)*C^3*U^(3*w-1/2) := by rw [he]; ring
       _ ≤ _ := by gcongr; norm_num

private theorem secondSourceFactor_2 {U w C r1 puvv z : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hr1 : |r1| ≤ C*U^(w+1))
    (hpuvv : |puvv| ≤ C*U^(2*w-1))
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    : |(1/2:ℝ)*r1*puvv*z| ≤ (1/2:ℝ)*C^9*U^(3*w-1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(3*w-1/2) = U^(w+1)*U^(2*w-1)*U^((-1/2:ℝ)) := by
    conv_lhs => rw [show 3*w-1/2 = (w+1)+(2*w-1)+((-1/2:ℝ)) by ring]
    simp only [Real.rpow_add hU]
  calc |(1/2:ℝ)*r1*puvv*z| = (1/2:ℝ) * |r1| * |puvv| * |z| := by simp only [abs_mul]; norm_num
       _ ≤ (1/2:ℝ)*(C*U^(w+1))*(C*U^(2*w-1))*(C*U^((-1/2:ℝ))) := by gcongr
       _ = (1/2:ℝ)*C^3*U^(3*w-1/2) := by rw [he]; ring
       _ ≤ _ := by gcongr; norm_num

private theorem secondSourceFactor_3 {U w C r1 r2 pu z : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hr1 : |r1| ≤ C*U^(w+1))
    (hr2 : |r2| ≤ C*U^(2*w+1))
    (hpu : |pu| ≤ C*U^((-1:ℝ)))
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    : |(3/4:ℝ)*r1*r2*pu*z*z*z| ≤ (3/4:ℝ)*C^9*U^(3*w-1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(3*w-1/2) = U^(w+1)*U^(2*w+1)*U^((-1:ℝ))*U^((-1/2:ℝ))*U^((-1/2:ℝ))*U^((-1/2:ℝ)) := by
    conv_lhs => rw [show 3*w-1/2 = (w+1)+(2*w+1)+((-1:ℝ))+((-1/2:ℝ))+((-1/2:ℝ))+((-1/2:ℝ)) by ring]
    simp only [Real.rpow_add hU]
  calc |(3/4:ℝ)*r1*r2*pu*z*z*z| = (3/4:ℝ) * |r1| * |r2| * |pu| * |z| * |z| * |z| := by simp only [abs_mul]; norm_num
       _ ≤ (3/4:ℝ)*(C*U^(w+1))*(C*U^(2*w+1))*(C*U^((-1:ℝ)))*(C*U^((-1/2:ℝ)))*(C*U^((-1/2:ℝ)))*(C*U^((-1/2:ℝ))) := by gcongr
       _ = (3/4:ℝ)*C^6*U^(3*w-1/2) := by rw [he]; ring
       _ ≤ _ := by gcongr; norm_num

private theorem secondSourceFactor_4 {U w C r1 puv z : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hr1 : |r1| ≤ C*U^(w+1))
    (hpuv : |puv| ≤ C*U^(w-1))
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    : |(1/2:ℝ)*r1*r1*puv*z*z*z| ≤ (1/2:ℝ)*C^9*U^(3*w-1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(3*w-1/2) = U^(w+1)*U^(w+1)*U^(w-1)*U^((-1/2:ℝ))*U^((-1/2:ℝ))*U^((-1/2:ℝ)) := by
    conv_lhs => rw [show 3*w-1/2 = (w+1)+(w+1)+(w-1)+((-1/2:ℝ))+((-1/2:ℝ))+((-1/2:ℝ)) by ring]
    simp only [Real.rpow_add hU]
  calc |(1/2:ℝ)*r1*r1*puv*z*z*z| = (1/2:ℝ) * |r1| * |r1| * |puv| * |z| * |z| * |z| := by simp only [abs_mul]; norm_num
       _ ≤ (1/2:ℝ)*(C*U^(w+1))*(C*U^(w+1))*(C*U^(w-1))*(C*U^((-1/2:ℝ)))*(C*U^((-1/2:ℝ)))*(C*U^((-1/2:ℝ))) := by gcongr
       _ = (1/2:ℝ)*C^6*U^(3*w-1/2) := by rw [he]; ring
       _ ≤ _ := by gcongr; norm_num

private theorem secondSourceFactor_5 {U w C r1 pu z : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hr1 : |r1| ≤ C*U^(w+1))
    (hpu : |pu| ≤ C*U^((-1:ℝ)))
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    : |(3/8:ℝ)*r1*r1*r1*pu*z*z*z*z*z| ≤ (3/8:ℝ)*C^9*U^(3*w-1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(3*w-1/2) = U^(w+1)*U^(w+1)*U^(w+1)*U^((-1:ℝ))*U^((-1/2:ℝ))*U^((-1/2:ℝ))*U^((-1/2:ℝ))*U^((-1/2:ℝ))*U^((-1/2:ℝ)) := by
    conv_lhs => rw [show 3*w-1/2 = (w+1)+(w+1)+(w+1)+((-1:ℝ))+((-1/2:ℝ))+((-1/2:ℝ))+((-1/2:ℝ))+((-1/2:ℝ))+((-1/2:ℝ)) by ring]
    simp only [Real.rpow_add hU]
  calc |(3/8:ℝ)*r1*r1*r1*pu*z*z*z*z*z| = (3/8:ℝ) * |r1| * |r1| * |r1| * |pu| * |z| * |z| * |z| * |z| * |z| := by simp only [abs_mul]; norm_num
       _ ≤ (3/8:ℝ)*(C*U^(w+1))*(C*U^(w+1))*(C*U^(w+1))*(C*U^((-1:ℝ)))*(C*U^((-1/2:ℝ)))*(C*U^((-1/2:ℝ)))*(C*U^((-1/2:ℝ)))*(C*U^((-1/2:ℝ)))*(C*U^((-1/2:ℝ))) := by gcongr
       _ = (3/8:ℝ)*C^9*U^(3*w-1/2) := by rw [he]; ring

/-- Graph node H4-EXT (H4-CHECK L237–240): the second Q jet
has the integrable weight 3w-1/2, using the derived exterior rows only. -/
theorem h4Ext_source_second_factor_bound {U w C r1 r2 r3 pu puv puvv z : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hr1 : |r1| ≤ C*U^(w+1))
    (hr2 : |r2| ≤ C*U^(2*w+1))
    (hr3 : |r3| ≤ C*U^(3*w+1))
    (hpu : |pu| ≤ C*U^((-1:ℝ)))
    (hpuv : |puv| ≤ C*U^(w-1))
    (hpuvv : |puvv| ≤ C*U^(2*w-1))
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    : |(1/2:ℝ)*r3*pu*z+(1:ℝ)*r2*puv*z+(1/2:ℝ)*r1*puvv*z-(3/4:ℝ)*r1*r2*pu*z*z*z-(1/2:ℝ)*r1*r1*puv*z*z*z+(3/8:ℝ)*r1*r1*r1*pu*z*z*z*z*z| ≤ 10*C^9*U^(3*w-1/2) := by
  have hb0 := secondSourceFactor_0 hU hC hr3 hpu hz
  have hb1 := secondSourceFactor_1 hU hC hr2 hpuv hz
  have hb2 := secondSourceFactor_2 hU hC hr1 hpuvv hz
  have hb3 := secondSourceFactor_3 hU hC hr1 hr2 hpu hz
  have hb4 := secondSourceFactor_4 hU hC hr1 hpuv hz
  have hb5 := secondSourceFactor_5 hU hC hr1 hpu hz
  let t0 : ℝ := (1/2:ℝ)*r3*pu*z
  let t1 : ℝ := (1:ℝ)*r2*puv*z
  let t2 : ℝ := (1/2:ℝ)*r1*puvv*z
  let t3 : ℝ := (3/4:ℝ)*r1*r2*pu*z*z*z
  let t4 : ℝ := (1/2:ℝ)*r1*r1*puv*z*z*z
  let t5 : ℝ := (3/8:ℝ)*r1*r1*r1*pu*z*z*z*z*z
  have ht0 : |t0| ≤ |t0| := le_rfl
  have ht1 : |t0+t1| ≤ |t0|+|t1| :=
    (abs_add_le (t0) t1).trans (add_le_add ht0 le_rfl)
  have ht2 : |t0+t1+t2| ≤ |t0|+|t1|+|t2| :=
    (abs_add_le (t0+t1) t2).trans (add_le_add ht1 le_rfl)
  have ht3 : |t0+t1+t2-t3| ≤ |t0|+|t1|+|t2|+|t3| :=
    (abs_sub (t0+t1+t2) t3).trans (add_le_add ht2 le_rfl)
  have ht4 : |t0+t1+t2-t3-t4| ≤ |t0|+|t1|+|t2|+|t3|+|t4| :=
    (abs_sub (t0+t1+t2-t3) t4).trans (add_le_add ht3 le_rfl)
  have ht5 : |t0+t1+t2-t3-t4+t5| ≤ |t0|+|t1|+|t2|+|t3|+|t4|+|t5| :=
    (abs_add_le (t0+t1+t2-t3-t4) t5).trans (add_le_add ht4 le_rfl)
  have ht : |(1/2:ℝ)*r3*pu*z+(1:ℝ)*r2*puv*z+(1/2:ℝ)*r1*puvv*z-(3/4:ℝ)*r1*r2*pu*z*z*z-(1/2:ℝ)*r1*r1*puv*z*z*z+(3/8:ℝ)*r1*r1*r1*pu*z*z*z*z*z| ≤ |(1/2:ℝ)*r3*pu*z|+|(1:ℝ)*r2*puv*z|+|(1/2:ℝ)*r1*puvv*z|+|(3/4:ℝ)*r1*r2*pu*z*z*z|+|(1/2:ℝ)*r1*r1*puv*z*z*z|+|(3/8:ℝ)*r1*r1*r1*pu*z*z*z*z*z| := ht5
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  linarith only [ht,hb0,hb1,hb2,hb3,hb4,hb5,show 0 ≤ C^9*U^(3*w-1/2) by positivity]

/-- Graph node H4-EXT (H4-CHECK L237–240): the actual second
commuted source has the integrable weight 3w-1/2, from C3 scalar/C4
radius and derived Prop.5.1 rows, with a point-independent coefficient. -/
theorem h4Ext_source_second_bound_of_inputs {Q : Rectangle} {Λ U w C : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ Q.domain Ω r φ)
    (hr : ∀ q ∈ Q.domain, 0 < r q) {p : ℝ × ℝ} (hp : p ∈ Q.domain)
    (hU : 0 < U) (hC : 2 ≤ C) (hB0IN51_radius : U/4 ≤ r p)
    (hB0IN51_r1 : |v Q 1 r p| ≤ C*U^(w+1))
    (hB0IN51_r2 : |v Q 2 r p| ≤ C*U^(2*w+1))
    (hB0IN51_r3 : |v Q 3 r p| ≤ C*U^(3*w+1))
    (hB0IN51_pu : |partialU Q.domain φ p| ≤ C*U^((-1:ℝ)))
    (hB0IN51_puv : |v Q 1 (partialU Q.domain φ) p| ≤ C*U^(w-1))
    (hB0IN51_puvv : |v Q 2 (partialU Q.domain φ) p| ≤ C*U^(2*w-1))
    : |v Q 2 (fun q => partialV Q.domain r q*partialU Q.domain φ q/(2*Real.sqrt (r q))) p| ≤
      10*C^9*U^(3*w-1/2) := by
  have hz : |(Real.sqrt (r p))⁻¹| ≤ C*U^(-1/2:ℝ) := by
    simpa only [neg_div] using h4Rii_invSqrt_bound hU hC hB0IN51_radius
  have hh := h4Ext_source_second_factor_bound hU
    (le_trans (by norm_num : (1:ℝ) ≤ 2) hC)
    hB0IN51_r1 hB0IN51_r2 hB0IN51_r3 hB0IN51_pu hB0IN51_puv hB0IN51_puvv hz
  have he := h4Ext_source_second_products hsol hr hp
  dsimp only at he
  rw [he]
  simpa only [pow_succ,pow_zero,mul_one,one_mul,mul_assoc] using hh
end

-- Normalization of the exterior source products.
section
/-- Graph node H4-EXT (H4-CHECK L75–79,237): normalize the thirteen
physical products with z the inverse square root, before applying their
separate weight estimates. -/
theorem h4Ext_products_normalize (s pu r4 r1 r2 r3 ru ruv ruvv pv puv pvv puvv pvvv : ℝ) :
    pu*r4/(2*s)-2*puvv*r1^2/s^3-15*pu*r1^4/(16*s^7)-3*pu*r2^2/(4*s^3)+
      3*puv*r3/(2*s)+3*puvv*r2/(2*s)+9*puv*r1^3/(8*s^5)-
      13*puv*r1*r2/(4*s^3)-5*pu*r1*r3/(4*s^3)-pvv*r1*ruv/(2*s^3)-
      pv*r1*ruvv/(4*s^3)-pvvv*r1*ru/(4*s^3)+9*pu*r1^2*r2/(4*s^5) =
    (1/2:ℝ)*pu*r4*s⁻¹-(2:ℝ)*puvv*r1*r1*s⁻¹*s⁻¹*s⁻¹-
      (15/16:ℝ)*pu*r1*r1*r1*r1*s⁻¹*s⁻¹*s⁻¹*s⁻¹*s⁻¹*s⁻¹*s⁻¹-
      (3/4:ℝ)*pu*r2*r2*s⁻¹*s⁻¹*s⁻¹+(3/2:ℝ)*puv*r3*s⁻¹+
      (3/2:ℝ)*puvv*r2*s⁻¹+(9/8:ℝ)*puv*r1*r1*r1*s⁻¹*s⁻¹*s⁻¹*s⁻¹*s⁻¹-
      (13/4:ℝ)*puv*r1*r2*s⁻¹*s⁻¹*s⁻¹-(5/4:ℝ)*pu*r1*r3*s⁻¹*s⁻¹*s⁻¹-
      (1/2:ℝ)*pvv*r1*ruv*s⁻¹*s⁻¹*s⁻¹-(1/4:ℝ)*pv*r1*ruvv*s⁻¹*s⁻¹*s⁻¹-
      (1/4:ℝ)*pvvv*r1*ru*s⁻¹*s⁻¹*s⁻¹+
      (9/4:ℝ)*pu*r1*r1*r2*s⁻¹*s⁻¹*s⁻¹*s⁻¹*s⁻¹ := by
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]
  ring
end

-- Weight bounds for the exterior source products.
section
open Set B0.Hyp51

private theorem exteriorFactor_0 {U w C pu r4 z : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hpu : |pu| ≤ C*U^(-1:ℝ))
    (hr4 : |r4| ≤ C*U^(4*w+1))
    (hz : |z| ≤ C*U^(-1/2:ℝ))
    : |(1/2:ℝ)*pu*r4*z| ≤ (1/2:ℝ)*C^12*U^(4*w-1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(4*w-1/2) = U^(-1:ℝ)*U^(4*w+1)*U^(-1/2:ℝ) := by
    rw [show 4*w-1/2 = (-1)+(4*w+1)+(-1/2) by ring]
    simp only [Real.rpow_add hU]
  calc |(1/2:ℝ)*pu*r4*z| = (1/2:ℝ)*|pu| * |r4| * |z| := by simp only [abs_mul]; norm_num
       _ ≤ (1/2:ℝ)*(C*U^(-1:ℝ))*(C*U^(4*w+1))*(C*U^(-1/2:ℝ)) := by gcongr
       _ = (1/2:ℝ)*C^3*U^(4*w-1/2) := by rw [he] <;> ring
       _ ≤ _ := by gcongr <;> norm_num

private theorem exteriorFactor_1 {U w C puvv r1 z : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hpuvv : |puvv| ≤ C*U^(2*w-1))
    (hr1 : |r1| ≤ C*U^(w+1))
    (hz : |z| ≤ C*U^(-1/2:ℝ))
    : |(2:ℝ)*puvv*r1*r1*z*z*z| ≤ (2:ℝ)*C^12*U^(4*w-1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(4*w-1/2) = U^(2*w-1)*U^(w+1)*U^(w+1)*U^(-1/2:ℝ)*U^(-1/2:ℝ)*U^(-1/2:ℝ) := by
    rw [show 4*w-1/2 = (2*w-1)+(w+1)+(w+1)+(-1/2)+(-1/2)+(-1/2) by ring]
    simp only [Real.rpow_add hU]
  calc |(2:ℝ)*puvv*r1*r1*z*z*z| = (2:ℝ)*|puvv| * |r1| * |r1| * |z| * |z| * |z| := by simp only [abs_mul]; norm_num
       _ ≤ (2:ℝ)*(C*U^(2*w-1))*(C*U^(w+1))*(C*U^(w+1))*(C*U^(-1/2:ℝ))*(C*U^(-1/2:ℝ))*(C*U^(-1/2:ℝ)) := by gcongr
       _ = (2:ℝ)*C^6*U^(4*w-1/2) := by rw [he] <;> ring
       _ ≤ _ := by gcongr <;> norm_num

private theorem exteriorFactor_2 {U w C pu r1 z : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hpu : |pu| ≤ C*U^(-1:ℝ))
    (hr1 : |r1| ≤ C*U^(w+1))
    (hz : |z| ≤ C*U^(-1/2:ℝ))
    : |(15/16:ℝ)*pu*r1*r1*r1*r1*z*z*z*z*z*z*z| ≤ (15/16:ℝ)*C^12*U^(4*w-1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(4*w-1/2) = U^(-1:ℝ)*U^(w+1)*U^(w+1)*U^(w+1)*U^(w+1)*U^(-1/2:ℝ)*U^(-1/2:ℝ)*U^(-1/2:ℝ)*U^(-1/2:ℝ)*U^(-1/2:ℝ)*U^(-1/2:ℝ)*U^(-1/2:ℝ) := by
    rw [show 4*w-1/2 = (-1)+(w+1)+(w+1)+(w+1)+(w+1)+(-1/2)+(-1/2)+(-1/2)+(-1/2)+(-1/2)+(-1/2)+(-1/2) by ring]
    simp only [Real.rpow_add hU]
  calc |(15/16:ℝ)*pu*r1*r1*r1*r1*z*z*z*z*z*z*z| = (15/16:ℝ)*|pu| * |r1| * |r1| * |r1| * |r1| * |z| * |z| * |z| * |z| * |z| * |z| * |z| := by simp only [abs_mul]; norm_num
       _ ≤ (15/16:ℝ)*(C*U^(-1:ℝ))*(C*U^(w+1))*(C*U^(w+1))*(C*U^(w+1))*(C*U^(w+1))*(C*U^(-1/2:ℝ))*(C*U^(-1/2:ℝ))*(C*U^(-1/2:ℝ))*(C*U^(-1/2:ℝ))*(C*U^(-1/2:ℝ))*(C*U^(-1/2:ℝ))*(C*U^(-1/2:ℝ)) := by gcongr
       _ = (15/16:ℝ)*C^12*U^(4*w-1/2) := by rw [he] <;> ring
       _ ≤ _ := by gcongr <;> norm_num

private theorem exteriorFactor_3 {U w C pu r2 z : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hpu : |pu| ≤ C*U^(-1:ℝ))
    (hr2 : |r2| ≤ C*U^(2*w+1))
    (hz : |z| ≤ C*U^(-1/2:ℝ))
    : |(3/4:ℝ)*pu*r2*r2*z*z*z| ≤ (3/4:ℝ)*C^12*U^(4*w-1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(4*w-1/2) = U^(-1:ℝ)*U^(2*w+1)*U^(2*w+1)*U^(-1/2:ℝ)*U^(-1/2:ℝ)*U^(-1/2:ℝ) := by
    rw [show 4*w-1/2 = (-1)+(2*w+1)+(2*w+1)+(-1/2)+(-1/2)+(-1/2) by ring]
    simp only [Real.rpow_add hU]
  calc |(3/4:ℝ)*pu*r2*r2*z*z*z| = (3/4:ℝ)*|pu| * |r2| * |r2| * |z| * |z| * |z| := by simp only [abs_mul]; norm_num
       _ ≤ (3/4:ℝ)*(C*U^(-1:ℝ))*(C*U^(2*w+1))*(C*U^(2*w+1))*(C*U^(-1/2:ℝ))*(C*U^(-1/2:ℝ))*(C*U^(-1/2:ℝ)) := by gcongr
       _ = (3/4:ℝ)*C^6*U^(4*w-1/2) := by rw [he] <;> ring
       _ ≤ _ := by gcongr <;> norm_num

private theorem exteriorFactor_4 {U w C puv r3 z : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hpuv : |puv| ≤ C*U^(w-1))
    (hr3 : |r3| ≤ C*U^(3*w+1))
    (hz : |z| ≤ C*U^(-1/2:ℝ))
    : |(3/2:ℝ)*puv*r3*z| ≤ (3/2:ℝ)*C^12*U^(4*w-1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(4*w-1/2) = U^(w-1)*U^(3*w+1)*U^(-1/2:ℝ) := by
    rw [show 4*w-1/2 = (w-1)+(3*w+1)+(-1/2) by ring]
    simp only [Real.rpow_add hU]
  calc |(3/2:ℝ)*puv*r3*z| = (3/2:ℝ)*|puv| * |r3| * |z| := by simp only [abs_mul]; norm_num
       _ ≤ (3/2:ℝ)*(C*U^(w-1))*(C*U^(3*w+1))*(C*U^(-1/2:ℝ)) := by gcongr
       _ = (3/2:ℝ)*C^3*U^(4*w-1/2) := by rw [he] <;> ring
       _ ≤ _ := by gcongr <;> norm_num

private theorem exteriorFactor_5 {U w C puvv r2 z : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hpuvv : |puvv| ≤ C*U^(2*w-1))
    (hr2 : |r2| ≤ C*U^(2*w+1))
    (hz : |z| ≤ C*U^(-1/2:ℝ))
    : |(3/2:ℝ)*puvv*r2*z| ≤ (3/2:ℝ)*C^12*U^(4*w-1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(4*w-1/2) = U^(2*w-1)*U^(2*w+1)*U^(-1/2:ℝ) := by
    rw [show 4*w-1/2 = (2*w-1)+(2*w+1)+(-1/2) by ring]
    simp only [Real.rpow_add hU]
  calc |(3/2:ℝ)*puvv*r2*z| = (3/2:ℝ)*|puvv| * |r2| * |z| := by simp only [abs_mul]; norm_num
       _ ≤ (3/2:ℝ)*(C*U^(2*w-1))*(C*U^(2*w+1))*(C*U^(-1/2:ℝ)) := by gcongr
       _ = (3/2:ℝ)*C^3*U^(4*w-1/2) := by rw [he] <;> ring
       _ ≤ _ := by gcongr <;> norm_num

private theorem exteriorFactor_6 {U w C puv r1 z : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hpuv : |puv| ≤ C*U^(w-1))
    (hr1 : |r1| ≤ C*U^(w+1))
    (hz : |z| ≤ C*U^(-1/2:ℝ))
    : |(9/8:ℝ)*puv*r1*r1*r1*z*z*z*z*z| ≤ (9/8:ℝ)*C^12*U^(4*w-1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(4*w-1/2) = U^(w-1)*U^(w+1)*U^(w+1)*U^(w+1)*U^(-1/2:ℝ)*U^(-1/2:ℝ)*U^(-1/2:ℝ)*U^(-1/2:ℝ)*U^(-1/2:ℝ) := by
    rw [show 4*w-1/2 = (w-1)+(w+1)+(w+1)+(w+1)+(-1/2)+(-1/2)+(-1/2)+(-1/2)+(-1/2) by ring]
    simp only [Real.rpow_add hU]
  calc |(9/8:ℝ)*puv*r1*r1*r1*z*z*z*z*z| = (9/8:ℝ)*|puv| * |r1| * |r1| * |r1| * |z| * |z| * |z| * |z| * |z| := by simp only [abs_mul]; norm_num
       _ ≤ (9/8:ℝ)*(C*U^(w-1))*(C*U^(w+1))*(C*U^(w+1))*(C*U^(w+1))*(C*U^(-1/2:ℝ))*(C*U^(-1/2:ℝ))*(C*U^(-1/2:ℝ))*(C*U^(-1/2:ℝ))*(C*U^(-1/2:ℝ)) := by gcongr
       _ = (9/8:ℝ)*C^9*U^(4*w-1/2) := by rw [he] <;> ring
       _ ≤ _ := by gcongr <;> norm_num

private theorem exteriorFactor_7 {U w C puv r1 r2 z : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hpuv : |puv| ≤ C*U^(w-1))
    (hr1 : |r1| ≤ C*U^(w+1))
    (hr2 : |r2| ≤ C*U^(2*w+1))
    (hz : |z| ≤ C*U^(-1/2:ℝ))
    : |(13/4:ℝ)*puv*r1*r2*z*z*z| ≤ (13/4:ℝ)*C^12*U^(4*w-1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(4*w-1/2) = U^(w-1)*U^(w+1)*U^(2*w+1)*U^(-1/2:ℝ)*U^(-1/2:ℝ)*U^(-1/2:ℝ) := by
    rw [show 4*w-1/2 = (w-1)+(w+1)+(2*w+1)+(-1/2)+(-1/2)+(-1/2) by ring]
    simp only [Real.rpow_add hU]
  calc |(13/4:ℝ)*puv*r1*r2*z*z*z| = (13/4:ℝ)*|puv| * |r1| * |r2| * |z| * |z| * |z| := by simp only [abs_mul]; norm_num
       _ ≤ (13/4:ℝ)*(C*U^(w-1))*(C*U^(w+1))*(C*U^(2*w+1))*(C*U^(-1/2:ℝ))*(C*U^(-1/2:ℝ))*(C*U^(-1/2:ℝ)) := by gcongr
       _ = (13/4:ℝ)*C^6*U^(4*w-1/2) := by rw [he] <;> ring
       _ ≤ _ := by gcongr <;> norm_num

private theorem exteriorFactor_8 {U w C pu r1 r3 z : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hpu : |pu| ≤ C*U^(-1:ℝ))
    (hr1 : |r1| ≤ C*U^(w+1))
    (hr3 : |r3| ≤ C*U^(3*w+1))
    (hz : |z| ≤ C*U^(-1/2:ℝ))
    : |(5/4:ℝ)*pu*r1*r3*z*z*z| ≤ (5/4:ℝ)*C^12*U^(4*w-1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(4*w-1/2) = U^(-1:ℝ)*U^(w+1)*U^(3*w+1)*U^(-1/2:ℝ)*U^(-1/2:ℝ)*U^(-1/2:ℝ) := by
    rw [show 4*w-1/2 = (-1)+(w+1)+(3*w+1)+(-1/2)+(-1/2)+(-1/2) by ring]
    simp only [Real.rpow_add hU]
  calc |(5/4:ℝ)*pu*r1*r3*z*z*z| = (5/4:ℝ)*|pu| * |r1| * |r3| * |z| * |z| * |z| := by simp only [abs_mul]; norm_num
       _ ≤ (5/4:ℝ)*(C*U^(-1:ℝ))*(C*U^(w+1))*(C*U^(3*w+1))*(C*U^(-1/2:ℝ))*(C*U^(-1/2:ℝ))*(C*U^(-1/2:ℝ)) := by gcongr
       _ = (5/4:ℝ)*C^6*U^(4*w-1/2) := by rw [he] <;> ring
       _ ≤ _ := by gcongr <;> norm_num

private theorem exteriorFactor_9 {U w C pvv r1 ruv z : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hpvv : |pvv| ≤ C*U^(2*w))
    (hr1 : |r1| ≤ C*U^(w+1))
    (hruv : |ruv| ≤ C*U^(w))
    (hz : |z| ≤ C*U^(-1/2:ℝ))
    : |(1/2:ℝ)*pvv*r1*ruv*z*z*z| ≤ (1/2:ℝ)*C^12*U^(4*w-1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(4*w-1/2) = U^(2*w)*U^(w+1)*U^(w)*U^(-1/2:ℝ)*U^(-1/2:ℝ)*U^(-1/2:ℝ) := by
    rw [show 4*w-1/2 = (2*w)+(w+1)+(w)+(-1/2)+(-1/2)+(-1/2) by ring]
    simp only [Real.rpow_add hU]
  calc |(1/2:ℝ)*pvv*r1*ruv*z*z*z| = (1/2:ℝ)*|pvv| * |r1| * |ruv| * |z| * |z| * |z| := by simp only [abs_mul]; norm_num
       _ ≤ (1/2:ℝ)*(C*U^(2*w))*(C*U^(w+1))*(C*U^(w))*(C*U^(-1/2:ℝ))*(C*U^(-1/2:ℝ))*(C*U^(-1/2:ℝ)) := by gcongr
       _ = (1/2:ℝ)*C^6*U^(4*w-1/2) := by rw [he] <;> ring
       _ ≤ _ := by gcongr <;> norm_num

private theorem exteriorFactor_10 {U w C pv r1 ruvv z : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hpv : |pv| ≤ C*U^(w))
    (hr1 : |r1| ≤ C*U^(w+1))
    (hruvv : |ruvv| ≤ C*U^(2*w))
    (hz : |z| ≤ C*U^(-1/2:ℝ))
    : |(1/4:ℝ)*pv*r1*ruvv*z*z*z| ≤ (1/4:ℝ)*C^12*U^(4*w-1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(4*w-1/2) = U^(w)*U^(w+1)*U^(2*w)*U^(-1/2:ℝ)*U^(-1/2:ℝ)*U^(-1/2:ℝ) := by
    rw [show 4*w-1/2 = (w)+(w+1)+(2*w)+(-1/2)+(-1/2)+(-1/2) by ring]
    simp only [Real.rpow_add hU]
  calc |(1/4:ℝ)*pv*r1*ruvv*z*z*z| = (1/4:ℝ)*|pv| * |r1| * |ruvv| * |z| * |z| * |z| := by simp only [abs_mul]; norm_num
       _ ≤ (1/4:ℝ)*(C*U^(w))*(C*U^(w+1))*(C*U^(2*w))*(C*U^(-1/2:ℝ))*(C*U^(-1/2:ℝ))*(C*U^(-1/2:ℝ)) := by gcongr
       _ = (1/4:ℝ)*C^6*U^(4*w-1/2) := by rw [he] <;> ring
       _ ≤ _ := by gcongr <;> norm_num

private theorem exteriorFactor_11 {U w C pvvv r1 ru z : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hpvvv : |pvvv| ≤ C*U^(3*w))
    (hr1 : |r1| ≤ C*U^(w+1))
    (hru : |ru| ≤ C*U^(0:ℝ))
    (hz : |z| ≤ C*U^(-1/2:ℝ))
    : |(1/4:ℝ)*pvvv*r1*ru*z*z*z| ≤ (1/4:ℝ)*C^12*U^(4*w-1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(4*w-1/2) = U^(3*w)*U^(w+1)*U^(0:ℝ)*U^(-1/2:ℝ)*U^(-1/2:ℝ)*U^(-1/2:ℝ) := by
    rw [show 4*w-1/2 = (3*w)+(w+1)+(0)+(-1/2)+(-1/2)+(-1/2) by ring]
    simp only [Real.rpow_add hU]
  calc |(1/4:ℝ)*pvvv*r1*ru*z*z*z| = (1/4:ℝ)*|pvvv| * |r1| * |ru| * |z| * |z| * |z| := by simp only [abs_mul]; norm_num
       _ ≤ (1/4:ℝ)*(C*U^(3*w))*(C*U^(w+1))*(C*U^(0:ℝ))*(C*U^(-1/2:ℝ))*(C*U^(-1/2:ℝ))*(C*U^(-1/2:ℝ)) := by gcongr
       _ = (1/4:ℝ)*C^6*U^(4*w-1/2) := by rw [he] <;> ring
       _ ≤ _ := by gcongr <;> norm_num

private theorem exteriorFactor_12 {U w C pu r1 r2 z : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hpu : |pu| ≤ C*U^(-1:ℝ))
    (hr1 : |r1| ≤ C*U^(w+1))
    (hr2 : |r2| ≤ C*U^(2*w+1))
    (hz : |z| ≤ C*U^(-1/2:ℝ))
    : |(9/4:ℝ)*pu*r1*r1*r2*z*z*z*z*z| ≤ (9/4:ℝ)*C^12*U^(4*w-1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(4*w-1/2) = U^(-1:ℝ)*U^(w+1)*U^(w+1)*U^(2*w+1)*U^(-1/2:ℝ)*U^(-1/2:ℝ)*U^(-1/2:ℝ)*U^(-1/2:ℝ)*U^(-1/2:ℝ) := by
    rw [show 4*w-1/2 = (-1)+(w+1)+(w+1)+(2*w+1)+(-1/2)+(-1/2)+(-1/2)+(-1/2)+(-1/2) by ring]
    simp only [Real.rpow_add hU]
  calc |(9/4:ℝ)*pu*r1*r1*r2*z*z*z*z*z| = (9/4:ℝ)*|pu| * |r1| * |r1| * |r2| * |z| * |z| * |z| * |z| * |z| := by simp only [abs_mul]; norm_num
       _ ≤ (9/4:ℝ)*(C*U^(-1:ℝ))*(C*U^(w+1))*(C*U^(w+1))*(C*U^(2*w+1))*(C*U^(-1/2:ℝ))*(C*U^(-1/2:ℝ))*(C*U^(-1/2:ℝ))*(C*U^(-1/2:ℝ))*(C*U^(-1/2:ℝ)) := by gcongr
       _ = (9/4:ℝ)*C^9*U^(4*w-1/2) := by rw [he] <;> ring
       _ ≤ _ := by gcongr <;> norm_num

/-- Graph node H4-EXT (H4-CHECK L229–234): the thirteen source
products all have precisely weight 4w-1/2. Only the derived Prop.5.1
rows through scalar order three and radius order four are used. -/
theorem h4Ext_factor_bound {U w C pu r4 z r1 r2 r3 ru ruv ruvv pv puv pvv puvv pvvv : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hpu : |pu| ≤ C*U^(-1:ℝ))
    (hr4 : |r4| ≤ C*U^(4*w+1))
    (hz : |z| ≤ C*U^(-1/2:ℝ))
    (hr1 : |r1| ≤ C*U^(w+1))
    (hr2 : |r2| ≤ C*U^(2*w+1))
    (hr3 : |r3| ≤ C*U^(3*w+1))
    (hru : |ru| ≤ C*U^(0:ℝ))
    (hruv : |ruv| ≤ C*U^(w))
    (hruvv : |ruvv| ≤ C*U^(2*w))
    (hpv : |pv| ≤ C*U^(w))
    (hpuv : |puv| ≤ C*U^(w-1))
    (hpvv : |pvv| ≤ C*U^(2*w))
    (hpuvv : |puvv| ≤ C*U^(2*w-1))
    (hpvvv : |pvvv| ≤ C*U^(3*w))
    : |(1/2:ℝ)*pu*r4*z-(2:ℝ)*puvv*r1*r1*z*z*z-(15/16:ℝ)*pu*r1*r1*r1*r1*z*z*z*z*z*z*z-(3/4:ℝ)*pu*r2*r2*z*z*z+(3/2:ℝ)*puv*r3*z+(3/2:ℝ)*puvv*r2*z+(9/8:ℝ)*puv*r1*r1*r1*z*z*z*z*z-(13/4:ℝ)*puv*r1*r2*z*z*z-(5/4:ℝ)*pu*r1*r3*z*z*z-(1/2:ℝ)*pvv*r1*ruv*z*z*z-(1/4:ℝ)*pv*r1*ruvv*z*z*z-(1/4:ℝ)*pvvv*r1*ru*z*z*z+(9/4:ℝ)*pu*r1*r1*r2*z*z*z*z*z| ≤ 100*C^12*U^(4*w-1/2) := by
  have hb0 := exteriorFactor_0 hU hC hpu hr4 hz
  have hb1 := exteriorFactor_1 hU hC hpuvv hr1 hz
  have hb2 := exteriorFactor_2 hU hC hpu hr1 hz
  have hb3 := exteriorFactor_3 hU hC hpu hr2 hz
  have hb4 := exteriorFactor_4 hU hC hpuv hr3 hz
  have hb5 := exteriorFactor_5 hU hC hpuvv hr2 hz
  have hb6 := exteriorFactor_6 hU hC hpuv hr1 hz
  have hb7 := exteriorFactor_7 hU hC hpuv hr1 hr2 hz
  have hb8 := exteriorFactor_8 hU hC hpu hr1 hr3 hz
  have hb9 := exteriorFactor_9 hU hC hpvv hr1 hruv hz
  have hb10 := exteriorFactor_10 hU hC hpv hr1 hruvv hz
  have hb11 := exteriorFactor_11 hU hC hpvvv hr1 hru hz
  have hb12 := exteriorFactor_12 hU hC hpu hr1 hr2 hz
  let t0 : ℝ := (1/2:ℝ)*pu*r4*z
  let t1 : ℝ := (2:ℝ)*puvv*r1*r1*z*z*z
  let t2 : ℝ := (15/16:ℝ)*pu*r1*r1*r1*r1*z*z*z*z*z*z*z
  let t3 : ℝ := (3/4:ℝ)*pu*r2*r2*z*z*z
  let t4 : ℝ := (3/2:ℝ)*puv*r3*z
  let t5 : ℝ := (3/2:ℝ)*puvv*r2*z
  let t6 : ℝ := (9/8:ℝ)*puv*r1*r1*r1*z*z*z*z*z
  let t7 : ℝ := (13/4:ℝ)*puv*r1*r2*z*z*z
  let t8 : ℝ := (5/4:ℝ)*pu*r1*r3*z*z*z
  let t9 : ℝ := (1/2:ℝ)*pvv*r1*ruv*z*z*z
  let t10 : ℝ := (1/4:ℝ)*pv*r1*ruvv*z*z*z
  let t11 : ℝ := (1/4:ℝ)*pvvv*r1*ru*z*z*z
  let t12 : ℝ := (9/4:ℝ)*pu*r1*r1*r2*z*z*z*z*z
  have ht0 : |t0| ≤ |t0| := le_rfl
  have ht1 : |t0-t1| ≤ |t0|+|t1| :=
    (abs_sub (t0) t1).trans (add_le_add ht0 le_rfl)
  have ht2 : |t0-t1-t2| ≤ |t0|+|t1|+|t2| :=
    (abs_sub (t0-t1) t2).trans (add_le_add ht1 le_rfl)
  have ht3 : |t0-t1-t2-t3| ≤ |t0|+|t1|+|t2|+|t3| :=
    (abs_sub (t0-t1-t2) t3).trans (add_le_add ht2 le_rfl)
  have ht4 : |t0-t1-t2-t3+t4| ≤ |t0|+|t1|+|t2|+|t3|+|t4| :=
    (abs_add_le (t0-t1-t2-t3) t4).trans (add_le_add ht3 le_rfl)
  have ht5 : |t0-t1-t2-t3+t4+t5| ≤ |t0|+|t1|+|t2|+|t3|+|t4|+|t5| :=
    (abs_add_le (t0-t1-t2-t3+t4) t5).trans (add_le_add ht4 le_rfl)
  have ht6 : |t0-t1-t2-t3+t4+t5+t6| ≤ |t0|+|t1|+|t2|+|t3|+|t4|+|t5|+|t6| :=
    (abs_add_le (t0-t1-t2-t3+t4+t5) t6).trans (add_le_add ht5 le_rfl)
  have ht7 : |t0-t1-t2-t3+t4+t5+t6-t7| ≤ |t0|+|t1|+|t2|+|t3|+|t4|+|t5|+|t6|+|t7| :=
    (abs_sub (t0-t1-t2-t3+t4+t5+t6) t7).trans (add_le_add ht6 le_rfl)
  have ht8 : |t0-t1-t2-t3+t4+t5+t6-t7-t8| ≤ |t0|+|t1|+|t2|+|t3|+|t4|+|t5|+|t6|+|t7|+|t8| :=
    (abs_sub (t0-t1-t2-t3+t4+t5+t6-t7) t8).trans (add_le_add ht7 le_rfl)
  have ht9 : |t0-t1-t2-t3+t4+t5+t6-t7-t8-t9| ≤ |t0|+|t1|+|t2|+|t3|+|t4|+|t5|+|t6|+|t7|+|t8|+|t9| :=
    (abs_sub (t0-t1-t2-t3+t4+t5+t6-t7-t8) t9).trans (add_le_add ht8 le_rfl)
  have ht10 : |t0-t1-t2-t3+t4+t5+t6-t7-t8-t9-t10| ≤ |t0|+|t1|+|t2|+|t3|+|t4|+|t5|+|t6|+|t7|+|t8|+|t9|+|t10| :=
    (abs_sub (t0-t1-t2-t3+t4+t5+t6-t7-t8-t9) t10).trans (add_le_add ht9 le_rfl)
  have ht11 : |t0-t1-t2-t3+t4+t5+t6-t7-t8-t9-t10-t11| ≤ |t0|+|t1|+|t2|+|t3|+|t4|+|t5|+|t6|+|t7|+|t8|+|t9|+|t10|+|t11| :=
    (abs_sub (t0-t1-t2-t3+t4+t5+t6-t7-t8-t9-t10) t11).trans (add_le_add ht10 le_rfl)
  have ht12 : |t0-t1-t2-t3+t4+t5+t6-t7-t8-t9-t10-t11+t12| ≤ |t0|+|t1|+|t2|+|t3|+|t4|+|t5|+|t6|+|t7|+|t8|+|t9|+|t10|+|t11|+|t12| :=
    (abs_add_le (t0-t1-t2-t3+t4+t5+t6-t7-t8-t9-t10-t11) t12).trans (add_le_add ht11 le_rfl)
  linarith only [ht12,hb0,hb1,hb2,hb3,hb4,hb5,hb6,hb7,hb8,hb9,hb10,hb11,hb12,show 0 ≤ C^12*U^(4*w-1/2) by positivity]

private theorem exterior_algebra (s pu r4 r1 r2 r3 ru ruv ruvv pv puv pvv puvv pvvv : ℝ) :
    pu*r4/(2*s)-2*puvv*r1^2/s^3-15*pu*r1^4/(16*s^7)-3*pu*r2^2/(4*s^3)+
      3*puv*r3/(2*s)+3*puvv*r2/(2*s)+9*puv*r1^3/(8*s^5)-
      13*puv*r1*r2/(4*s^3)-5*pu*r1*r3/(4*s^3)-pvv*r1*ruv/(2*s^3)-
      pv*r1*ruvv/(4*s^3)-pvvv*r1*ru/(4*s^3)+9*pu*r1^2*r2/(4*s^5) = (1/2:ℝ)*pu*r4*s⁻¹-(2:ℝ)*puvv*r1*r1*s⁻¹*s⁻¹*s⁻¹-(15/16:ℝ)*pu*r1*r1*r1*r1*s⁻¹*s⁻¹*s⁻¹*s⁻¹*s⁻¹*s⁻¹*s⁻¹-(3/4:ℝ)*pu*r2*r2*s⁻¹*s⁻¹*s⁻¹+(3/2:ℝ)*puv*r3*s⁻¹+(3/2:ℝ)*puvv*r2*s⁻¹+(9/8:ℝ)*puv*r1*r1*r1*s⁻¹*s⁻¹*s⁻¹*s⁻¹*s⁻¹-(13/4:ℝ)*puv*r1*r2*s⁻¹*s⁻¹*s⁻¹-(5/4:ℝ)*pu*r1*r3*s⁻¹*s⁻¹*s⁻¹-(1/2:ℝ)*pvv*r1*ruv*s⁻¹*s⁻¹*s⁻¹-(1/4:ℝ)*pv*r1*ruvv*s⁻¹*s⁻¹*s⁻¹-(1/4:ℝ)*pvvv*r1*ru*s⁻¹*s⁻¹*s⁻¹+(9/4:ℝ)*pu*r1*r1*r2*s⁻¹*s⁻¹*s⁻¹*s⁻¹*s⁻¹ := by
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]
  ring

/-- Graph node H4-EXT (H4-CHECK L229–234): the actual exterior
commuted Q source has bound C' |u|^(4w-1/2), from the derived B0-IN51
rows at k=3. C'=100 C^12 is uniform in the point, including V=0. -/
theorem h4Ext_source_bound_of_inputs {Q : Rectangle} {Λ U w C : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ Q.domain Ω r φ)
    (hr : ∀ q ∈ Q.domain, 0 < r q) {p : ℝ × ℝ} (hp : p ∈ Q.domain)
    (hU : 0 < U) (hC : 2 ≤ C) (hB0IN51_radius : U/4 ≤ r p)
    (hB0IN51_pu : |partialU Q.domain φ p| ≤ C*U^(-1:ℝ))
    (hB0IN51_r4 : |v Q 4 r p| ≤ C*U^(4*w+1))
    (hB0IN51_r1 : |v Q 1 r p| ≤ C*U^(w+1))
    (hB0IN51_r2 : |v Q 2 r p| ≤ C*U^(2*w+1))
    (hB0IN51_r3 : |v Q 3 r p| ≤ C*U^(3*w+1))
    (hB0IN51_ru : |partialU Q.domain r p| ≤ C*U^(0:ℝ))
    (hB0IN51_ruv : |v Q 1 (partialU Q.domain r) p| ≤ C*U^(w))
    (hB0IN51_ruvv : |v Q 2 (partialU Q.domain r) p| ≤ C*U^(2*w))
    (hB0IN51_pv : |v Q 1 φ p| ≤ C*U^(w))
    (hB0IN51_puv : |v Q 1 (partialU Q.domain φ) p| ≤ C*U^(w-1))
    (hB0IN51_pvv : |v Q 2 φ p| ≤ C*U^(2*w))
    (hB0IN51_puvv : |v Q 2 (partialU Q.domain φ) p| ≤ C*U^(2*w-1))
    (hB0IN51_pvvv : |v Q 3 φ p| ≤ C*U^(3*w))
    : |v Q 3 (fun q => partialV Q.domain r q*partialU Q.domain φ q/(2*Real.sqrt (r q))) p| ≤
      100*C^12*U^(4*w-1/2) := by
  have hz : |(Real.sqrt (r p))⁻¹| ≤ C*U^(-1/2:ℝ) := by
    simpa only [neg_div] using h4Rii_invSqrt_bound hU hC hB0IN51_radius
  have hh := h4Ext_factor_bound hU (le_trans (by norm_num : (1:ℝ) ≤ 2) hC)
    hB0IN51_pu hB0IN51_r4 hz hB0IN51_r1 hB0IN51_r2 hB0IN51_r3 hB0IN51_ru hB0IN51_ruv hB0IN51_ruvv hB0IN51_pv hB0IN51_puv hB0IN51_pvv hB0IN51_puvv hB0IN51_pvvv
  have he := h4Ext_source_thirteen_products hsol hr hp
  dsimp only at he
  rw [he]
  rw [exterior_algebra]
  exact hh
end

end CriticalCollapse.C3Fwd
