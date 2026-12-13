module

public import CriticalCollapse.Proofs.H4Glue.ExteriorSource
public import CriticalCollapse.Proofs.H4Glue.SqrtBound

@[expose] public section
namespace CriticalCollapse.H4Glue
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

end CriticalCollapse.H4Glue
