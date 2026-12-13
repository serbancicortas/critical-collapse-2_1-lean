module

public import CriticalCollapse.Proofs.H4Glue.ExteriorSecondSource

@[expose] public section
namespace CriticalCollapse.H4Glue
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

end CriticalCollapse.H4Glue
