module

public import CriticalCollapse.Proofs.H4Glue.Mix
public import CriticalCollapse.Proofs.Trans.H4Commuted

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set B0.Hyp51

/-- Graph node H4-EXT (H4-CHECK L229–234): differentiating the wave
source raises only the V regularity of the u jet. The second V jet
of A*B is C1 when A is C3, B is C2 and B_V=G is C2. This is the
regularity needed for the third frozen within-domain V derivative. -/
theorem h4Ext_source_product_regular {Q : Rectangle} {A B G : ℝ × ℝ → ℝ}
    (hA : ContDiffOn ℝ 3 A Q.domain) (hB : ContDiffOn ℝ 2 B Q.domain)
    (hG : ContDiffOn ℝ 2 G Q.domain)
    (he : EqOn (v Q 1 B) G Q.domain) :
    ContDiffOn ℝ 1 (v Q 2 (fun p => A p*B p)) Q.domain ∧
    EqOn (v Q 3 (fun p => A p*B p))
      (fun p => v Q 3 A p*B p+3*v Q 2 A p*G p+
        3*v Q 1 A p*v Q 1 G p+A p*v Q 2 G p) Q.domain := by
  have he2 : EqOn (v Q 2 B) (v Q 1 G) Q.domain := by
    intro p hp
    exact Calc.iterate_partialV_congr 1 he hp
  have h2 := (v2_eq Q ((hA.of_le (by norm_num)).mul hB)
    (v2_mul (v2_frozen Q (hA.of_le (by norm_num))) (v2_frozen Q hB))).2
  have h2' : EqOn (v Q 2 (fun p => A p*B p))
      (fun p => v Q 2 A p*B p+2*v Q 1 A p*G p+A p*v Q 1 G p) Q.domain := by
    intro p hp
    rw [h2 hp]
    dsimp only
    rw [he hp,he2 hp]
  have hreg : ContDiffOn ℝ 1
      (fun p => v Q 2 A p*B p+2*v Q 1 A p*G p+A p*v Q 1 G p) Q.domain :=
    (((v_regular Q 2 1 hA).mul (hB.of_le (by norm_num))).add
      ((contDiffOn_const.mul (v_regular Q 1 1 (hA.of_le (by norm_num)))).mul
        (hG.of_le (by norm_num)))).add
      ((hA.of_le (by norm_num)).mul (v_regular Q 1 1 hG))
  refine ⟨hreg.congr h2',?_⟩
  have hBjet : V3 Q B (v Q 1 B) (v Q 2 B) (v Q 2 G) :=
    ⟨v2_frozen Q hB,(vd_v Q 1 hG).congr he2 (fun _ _ => rfl)⟩
  have hj := v3_mul (v3_frozen Q hA) hBjet
  intro p hp
  have hder := (hj.2 p hp).congr_of_mem
    (fun t ht => h2 ⟨hp.1,ht⟩) hp.2
  have hder' := ((vd_partial Q ((hreg.congr h2').differentiableOn one_ne_zero)) p hp)
  have hJ := Calc.uniqueDiffOn_of_ordConnected Q.ordJ Q.nontrivialJ p.2 hp.2
  have hh := (hder'.derivWithin hJ).symm.trans (hder.derivWithin hJ)
  change v Q 3 (fun p => A p*B p) p = _ at hh
  rw [hh]
  dsimp only
  rw [he hp,he2 hp]

/-- Graph node H4-EXT (H4-CHECK L229–234): the actual exterior
source has a continuous third V derivative under the source C3 scalar
and C4 radius assumptions. No C4 scalar premise is used. -/
theorem h4Ext_source_third_continuous {Q : Rectangle} {Λ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ Q.domain Ω r φ)
    (hr : ∀ p ∈ Q.domain, 0 < r p) :
    ContDiffOn ℝ 1 (v Q 2
      (fun p => partialV Q.domain r p*partialU Q.domain φ p/(2*Real.sqrt (r p)))) Q.domain ∧
    ContinuousOn (v Q 3
      (fun p => partialV Q.domain r p*partialU Q.domain φ p/(2*Real.sqrt (r p)))) Q.domain := by
  have hi := inputs_of_solution hsol hr
  have hA : ContDiffOn ℝ 3
      (fun p => partialV Q.domain r p/(2*Real.sqrt (r p))) Q.domain :=
    (Calc.contDiffOn_partialV Q.unique hi.r_regular).div
      (contDiffOn_const.mul ((hi.r_regular.of_le (by norm_num)).sqrt
        (fun p hp => (hr p hp).ne')))
      (fun p hp => mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hr p hp)).ne')
  have hB := Calc.contDiffOn_partialU Q.unique (n := 2) hi.phi_regular
  have hG := G_regular hi
  have he : EqOn (v Q 1 (partialU Q.domain φ)) (G Q r φ) Q.domain := by
    intro p hp
    exact (lower_mixed Q 1 (hi.phi_regular.of_le (by norm_num)) hp).trans (hi.scalar_eq hp)
  have hh := h4Ext_source_product_regular hA hB hG he
  have hprod : EqOn (fun p => partialV Q.domain r p*partialU Q.domain φ p/(2*Real.sqrt (r p)))
      (fun p => (partialV Q.domain r p/(2*Real.sqrt (r p)))*partialU Q.domain φ p) Q.domain := by
    intro p _; ring
  have he2 := Calc.iterate_partialV_congr 2 hprod
  have he3 := Calc.iterate_partialV_congr 3 hprod
  refine ⟨hh.1.congr he2,?_⟩
  have hc : ContinuousOn
      (fun p => v Q 3 (fun p => partialV Q.domain r p/(2*Real.sqrt (r p))) p*partialU Q.domain φ p+
        3*v Q 2 (fun p => partialV Q.domain r p/(2*Real.sqrt (r p))) p*G Q r φ p+
        3*v Q 1 (fun p => partialV Q.domain r p/(2*Real.sqrt (r p))) p*v Q 1 (G Q r φ) p+
        (partialV Q.domain r p/(2*Real.sqrt (r p)))*v Q 2 (G Q r φ) p) Q.domain := by
    exact ((((v_regular Q 3 0 hA).continuousOn.mul hB.continuousOn).add
      ((continuousOn_const.mul (v_regular Q 2 0 (hA.of_le (by norm_num))).continuousOn).mul hG.continuousOn)).add
      ((continuousOn_const.mul (v_regular Q 1 0 (hA.of_le (by norm_num))).continuousOn).mul
        (v_regular Q 1 0 (hG.of_le (by norm_num))).continuousOn)).add
      (hA.continuousOn.mul (v_regular Q 2 0 hG).continuousOn)
  exact hc.congr (fun p hp => (he3 hp).trans (hh.2 hp))

/-- Graph node H4-EXT (H4-CHECK L229–234): the genuine thirteen-product
third source identity holds at C3 scalar/C4 radius regularity, including
the one-sided V=0 boundary. The top mixed jet is obtained from the wave
equation and is never assumed as a fourth scalar derivative. -/
theorem h4Ext_source_thirteen_products {Q : Rectangle} {Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ Q.domain Ω r φ)
    (hr : ∀ q ∈ Q.domain, 0 < r q) {p : ℝ × ℝ} (hp : p ∈ Q.domain) :
    let s := Real.sqrt (r p)
    let rV := v Q 1 r p
    let rVV := v Q 2 r p
    let rVVV := v Q 3 r p
    let rVVVV := v Q 4 r p
    let rU := partialU Q.domain r p
    let rUV := v Q 1 (partialU Q.domain r) p
    let rUVV := v Q 2 (partialU Q.domain r) p
    let φU := partialU Q.domain φ p
    let φV := v Q 1 φ p
    let φVV := v Q 2 φ p
    let φVVV := v Q 3 φ p
    let φUV := v Q 1 (partialU Q.domain φ) p
    let φUVV := v Q 2 (partialU Q.domain φ) p
    v Q 3 (fun q => partialV Q.domain r q*partialU Q.domain φ q/(2*Real.sqrt (r q))) p =
      φU*rVVVV/(2*s)-2*φUVV*rV^2/s^3-15*φU*rV^4/(16*s^7)-3*φU*rVV^2/(4*s^3)+
      3*φUV*rVVV/(2*s)+3*φUVV*rVV/(2*s)+9*φUV*rV^3/(8*s^5)-
      13*φUV*rV*rVV/(4*s^3)-5*φU*rV*rVVV/(4*s^3)-φVV*rV*rUV/(2*s^3)-
      φV*rV*rUVV/(4*s^3)-φVVV*rV*rU/(4*s^3)+9*φU*rV^2*rVV/(4*s^5) := by
  have hi := inputs_of_solution hsol hr
  have hr4 := hi.r_regular
  have hz3 : ContDiffOn ℝ 3 (fun p => (Real.sqrt (r p))⁻¹) Q.domain :=
    Trans.h4c_root_cd (hr4.of_le (by norm_num)) hr
  have hrv3 : ContDiffOn ℝ 3 (partialV Q.domain r) Q.domain :=
    Calc.contDiffOn_partialV Q.unique hr4
  have hj := v3_scale (1/2:ℝ) (v3_mul (v3_frozen Q hrv3) (v3_frozen Q hz3))
  let A := fun p => (1/2:ℝ)*(partialV Q.domain r p*(Real.sqrt (r p))⁻¹)
  have hA : ContDiffOn ℝ 3 A Q.domain := contDiffOn_const.mul (hrv3.mul hz3)
  have ha := v3_eq Q hA hj
  have hG := G_regular hi
  have hB := Calc.contDiffOn_partialU Q.unique (n := 2) hi.phi_regular
  have he : EqOn (v Q 1 (partialU Q.domain φ)) (G Q r φ) Q.domain := by
    intro q hq
    exact (lower_mixed Q 1 (hi.phi_regular.of_le (by norm_num)) hq).trans (hi.scalar_eq hq)
  have he2 : v Q 2 (partialU Q.domain φ) p = v Q 1 (G Q r φ) p :=
    Calc.iterate_partialV_congr 1 he hp
  have hI := Calc.uniqueDiffOn_of_ordConnected Q.ordI Q.nontrivialI p.1 hp.1
  have hm := ((order45_exists hi p hp).1.derivWithin hI).symm.trans
    ((Upg277.h4Mix_slice_of_solution hsol hr hp).derivWithin hI)
  have hs := (h4Ext_source_product_regular hA hB hG he).2 hp
  have hprod : EqOn (fun q => partialV Q.domain r q*partialU Q.domain φ q/(2*Real.sqrt (r q)))
      (fun q => A q*partialU Q.domain φ q) Q.domain := by
    intro q _
    dsimp [A]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hv := Calc.iterate_partialV_congr 3 hprod hp
  change v Q 3 (fun q => partialV Q.domain r q*partialU Q.domain φ q/(2*Real.sqrt (r q))) p = v Q 3 (fun q => A q*partialU Q.domain φ q) p at hv
  dsimp only
  rw [hv,hs]
  dsimp only
  rw [← he hp,← he2,hm,ha.1 hp,ha.2.1 hp,ha.2.2 hp]
  have hz1 := Trans.h4c_root1 Q.unique (hr4.of_le (by norm_num)) hr hp
  have hz2 := Trans.h4c_root2 Q.unique (hr4.of_le (by norm_num)) hr hp
  have hz3' := Trans.h4c_root3 Q.unique (hr4.of_le (by norm_num)) hr hp
  change v Q 1 (fun q => (Real.sqrt (r q))⁻¹) p = _ at hz1
  change v Q 2 (fun q => (Real.sqrt (r q))⁻¹) p = _ at hz2
  change v Q 3 (fun q => (Real.sqrt (r q))⁻¹) p = _ at hz3'
  dsimp only
  rw [hz1,hz2,hz3']
  have hsq : Real.sqrt (r p)^2=r p := Real.sq_sqrt (hr p hp).le
  have hsn : Real.sqrt (r p) ≠ 0 := (Real.sqrt_pos.mpr (hr p hp)).ne'
  dsimp [A]
  simp only [v,Function.iterate_succ_apply',Function.iterate_zero,id_eq]
  generalize hsval : Real.sqrt (r p) = s at hsq hsn ⊢
  rw [← hsq]
  field_simp [hsn]
  ring

end CriticalCollapse.H4Glue
