module

public import CriticalCollapse.Proofs.H4Glue.Mix
public import CriticalCollapse.Proofs.Trans.H4Commuted

@[expose] public section
namespace CriticalCollapse.C3Fwd

-- Regularity of the exterior wave source.
section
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
end

-- Agreement of rectangle and slice jets.
section
open Set B0.Hyp51

/-- Graph nodes H4-RII/H4-EXT (H4-CHECK L196–246): frozen V jets
on a solution rectangle equal the one-dimensional within-interval jets
of its outgoing slice, including both endpoints. -/
theorem h4Glue_slice_jets {Q : Rectangle} {k : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ k f Q.domain) {u : ℝ} (hu : u ∈ Q.I)
    (j : ℕ) (hj : j ≤ k) :
    EqOn (iteratedDerivWithin j (fun t => f (u,t)) Q.J)
      (fun t => v Q j f (u,t)) Q.J := by
  induction j with
  | zero => intro t _; rfl
  | succ j ih =>
    intro t ht
    rw [iteratedDerivWithin_succ]
    have he := derivWithin_congr (ih (by omega)) (ih (by omega) ht)
    rw [he]
    have hreg : ContDiffOn ℝ 1 (v Q j f) Q.domain :=
      v_regular Q j 1 (hf.of_le (by exact_mod_cast (show 1+j ≤ k by omega)))
    have hd := Calc.hasDerivWithinAt_slice_partialV hu
      ((hreg.differentiableOn one_ne_zero) (u,t) ⟨hu,ht⟩)
    simpa only [v,Function.iterate_succ_apply',Rectangle.domain] using hd.derivWithin
      (Calc.uniqueDiffOn_of_ordConnected Q.ordJ Q.nontrivialJ t ht)

/-- Graph node H4-EXT (H4-CHECK L237–243): identify the physical
second transport jet with the classical second within-cone jet using
only C3 scalar/C4 radius. This is the trace used by dominated recovery. -/
theorem h4Ext_second_transport_trace {Q : Rectangle} {Λ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ Q.domain Ω r φ)
    (hr : ∀ p ∈ Q.domain, 0 < r p) {u : ℝ} (hu : u ∈ Q.I) :
    EqOn (fun t => v Q 2 (fun p => Real.sqrt (r p)*partialV Q.domain φ p) (u,t))
      (iteratedDerivWithin 2
        (fun t => Real.sqrt (r (u,t))*derivWithin (fun v => φ (u,v)) Q.J t) Q.J) Q.J := by
  have hi := inputs_of_solution hsol hr
  have hF : ContDiffOn ℝ 2 (fun p => Real.sqrt (r p)*partialV Q.domain φ p) Q.domain :=
    ((hi.r_regular.of_le (by norm_num)).sqrt (fun p hp => (hr p hp).ne')).mul
      (Calc.contDiffOn_partialV Q.unique hi.phi_regular)
  have hφ1 := h4Glue_slice_jets (k := 3) hi.phi_regular hu 1 (by norm_num)
  have he : EqOn (fun t => Real.sqrt (r (u,t))*partialV Q.domain φ (u,t))
      (fun t => Real.sqrt (r (u,t))*derivWithin (fun v => φ (u,v)) Q.J t) Q.J := by
    intro t ht
    exact congrArg (fun z => Real.sqrt (r (u,t))*z)
      (by simpa only [iteratedDerivWithin_one,v,Function.iterate_one] using (hφ1 ht).symm)
  intro t ht
  exact ((h4Glue_slice_jets hF hu 2 le_rfl ht).symm).trans
    (iteratedDerivWithin_congr he ht)

/-- Graph node H4-EXT (H4-CHECK L240–243): the V derivative
of the physical Q2 jet is the continuous Q3 jet, at source C3 scalar
regularity and with a within derivative at V=0. -/
theorem h4Ext_second_source_derivative {Q : Rectangle} {Λ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ Q.domain Ω r φ)
    (hr : ∀ p ∈ Q.domain, 0 < r p) :
    VD Q (v Q 2 (fun p => partialV Q.domain r p*partialU Q.domain φ p/(2*Real.sqrt (r p))))
      (v Q 3 (fun p => partialV Q.domain r p*partialU Q.domain φ p/(2*Real.sqrt (r p)))) := by
  exact vd_partial Q ((h4Ext_source_third_continuous hsol hr).1.differentiableOn one_ne_zero)
end

-- Square-root jets in terms of radius jets.
section
open Set

/-- Graph node H4-EXT (H4-CHECK L237–246): the first three
within-domain square-root jets are determined by the radius jets.
This is the source square root, not an additional regularity input. -/
theorem h4Ext_sqrt_jets {a b x : ℝ} {r : ℝ → ℝ} (hab : a < b)
    (hr : ContDiffOn ℝ 3 r (Icc a b)) (hpos : ∀ y ∈ Icc a b, 0 < r y)
    (hx : x ∈ Icc a b) :
    let s := fun y => Real.sqrt (r y)
    derivWithin s (Icc a b) x = (1/2:ℝ)*derivWithin r (Icc a b) x*(s x)⁻¹ ∧
    iteratedDerivWithin 2 s (Icc a b) x =
      (1/2:ℝ)*iteratedDerivWithin 2 r (Icc a b) x*(s x)⁻¹-
        (1/4:ℝ)*(derivWithin r (Icc a b) x)^2*(s x)⁻¹^3 ∧
    iteratedDerivWithin 3 s (Icc a b) x =
      (1/2:ℝ)*iteratedDerivWithin 3 r (Icc a b) x*(s x)⁻¹-
        (3/4:ℝ)*derivWithin r (Icc a b) x*iteratedDerivWithin 2 r (Icc a b) x*(s x)⁻¹^3+
        (3/8:ℝ)*(derivWithin r (Icc a b) x)^3*(s x)⁻¹^5 := by
  let I := Icc a b
  let s := fun y => Real.sqrt (r y)
  have hI := uniqueDiffOn_Icc hab
  have hs : ContDiffOn ℝ 3 s I := hr.sqrt (fun y hy => (hpos y hy).ne')
  have hspos : 0 < s x := Real.sqrt_pos.mpr (hpos x hx)
  have hsq : EqOn (s*s) r I := by
    intro y hy
    exact Real.mul_self_sqrt (hpos y hy).le
  have hj (j : ℕ) (hj : j ≤ 3) :
      iteratedDerivWithin j r I x = ∑ k ∈ Finset.range (j+1),
        j.choose k*iteratedDerivWithin k s I x*iteratedDerivWithin (j-k) s I x := by
    rw [← iteratedDerivWithin_congr hsq hx]
    exact iteratedDerivWithin_mul hx hI ((hs.of_le (by exact_mod_cast hj)) x hx)
      ((hs.of_le (by exact_mod_cast hj)) x hx)
  have h1 := hj 1 (by omega)
  have h2 := hj 2 (by omega)
  have h3 := hj 3 le_rfl
  norm_num [Finset.sum_range_succ,iteratedDerivWithin_one] at h1 h2 h3
  dsimp only
  have he1 : derivWithin s I x = (1/2:ℝ)*derivWithin r I x*(s x)⁻¹ := by
    field_simp [hspos.ne']
    nlinarith only [h1]
  have he2 : iteratedDerivWithin 2 s I x =
      (1/2:ℝ)*iteratedDerivWithin 2 r I x*(s x)⁻¹-
        (1/4:ℝ)*(derivWithin r I x)^2*(s x)⁻¹^3 := by
    rw [he1] at h2
    field_simp [hspos.ne'] at h2 ⊢
    nlinarith only [h2]
  refine ⟨he1,he2,?_⟩
  change iteratedDerivWithin 3 s I x =
    (1/2:ℝ)*iteratedDerivWithin 3 r I x*(s x)⁻¹-
      (3/4:ℝ)*derivWithin r I x*iteratedDerivWithin 2 r I x*(s x)⁻¹^3+
      (3/8:ℝ)*(derivWithin r I x)^3*(s x)⁻¹^5
  rw [he1,he2] at h3
  field_simp [hspos.ne'] at h3 ⊢
  nlinarith only [h3]
end

-- The inverse square-root bound.
section
/-- Graph node H4-RII#exponent-bookkeeping, radius denominator
(H4MG-CLOSE L31, H4-CHECK L198–200): the source r>=U/4 converts every
inverse square root to the printed U^{-1/2} factor. -/
theorem h4Rii_invSqrt_bound {U r C : ℝ} (hU : 0 < U) (hC : 2 ≤ C)
    (hr : U/4 ≤ r) : |(Real.sqrt r)⁻¹| ≤ C*U^(-(1/2:ℝ)) := by
  have hr0 : 0 < r := (div_pos hU (by norm_num : (0:ℝ)<4)).trans_le hr
  have hsU : 0 < Real.sqrt U := Real.sqrt_pos.mpr hU
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have hs := Real.sqrt_le_sqrt hr
  rw [Real.sqrt_div hU.le] at hs
  norm_num at hs
  have hi : (Real.sqrt r)⁻¹ ≤ 2*(Real.sqrt U)⁻¹ := by
    rw [inv_eq_one_div,inv_eq_one_div, mul_one_div]
    apply (div_le_div_iff₀ hsr hsU).2
    nlinarith only [hs]
  have he : U^(-(1/2:ℝ)) = (Real.sqrt U)⁻¹ := by
    rw [Real.sqrt_eq_rpow,Real.rpow_neg hU.le]
  rw [abs_of_pos (inv_pos.mpr hsr),he]
  exact hi.trans (mul_le_mul_of_nonneg_right hC (inv_nonneg.mpr hsU.le))
end

-- Weight bounds for square-root jets.
section
open Set

private theorem sqrtWeight_1_0 {U w C r1 z : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hr1 : |r1| ≤ C*U^(w+1))
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    : |r1*z| ≤ C^8*U^(1*w+1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(1*w+1/2) = U^(w+1)*U^((-1/2:ℝ)) := by
    conv_lhs => rw [show 1*w+1/2 = (w+1)+((-1/2:ℝ)) by ring]
    simp only [Real.rpow_add hU]
  calc |r1*z| = |r1| * |z| := by simp only [abs_mul]
       _ ≤ (C*U^(w+1))*(C*U^((-1/2:ℝ))) := by gcongr
       _ = C^2*U^(1*w+1/2) := by rw [he]; ring
       _ ≤ _ := by gcongr; norm_num

private theorem sqrtWeight_2_0 {U w C r2 z : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hr2 : |r2| ≤ C*U^(2*w+1))
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    : |r2*z| ≤ C^8*U^(2*w+1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(2*w+1/2) = U^(2*w+1)*U^((-1/2:ℝ)) := by
    conv_lhs => rw [show 2*w+1/2 = (2*w+1)+((-1/2:ℝ)) by ring]
    simp only [Real.rpow_add hU]
  calc |r2*z| = |r2| * |z| := by simp only [abs_mul]
       _ ≤ (C*U^(2*w+1))*(C*U^((-1/2:ℝ))) := by gcongr
       _ = C^2*U^(2*w+1/2) := by rw [he]; ring
       _ ≤ _ := by gcongr; norm_num

private theorem sqrtWeight_2_1 {U w C r1 z : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hr1 : |r1| ≤ C*U^(w+1))
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    : |r1*r1*z*z*z| ≤ C^8*U^(2*w+1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(2*w+1/2) = U^(w+1)*U^(w+1)*U^((-1/2:ℝ))*U^((-1/2:ℝ))*U^((-1/2:ℝ)) := by
    conv_lhs => rw [show 2*w+1/2 = (w+1)+(w+1)+((-1/2:ℝ))+((-1/2:ℝ))+((-1/2:ℝ)) by ring]
    simp only [Real.rpow_add hU]
  calc |r1*r1*z*z*z| = |r1| * |r1| * |z| * |z| * |z| := by simp only [abs_mul]
       _ ≤ (C*U^(w+1))*(C*U^(w+1))*(C*U^((-1/2:ℝ)))*(C*U^((-1/2:ℝ)))*(C*U^((-1/2:ℝ))) := by gcongr
       _ = C^5*U^(2*w+1/2) := by rw [he]; ring
       _ ≤ _ := by gcongr; norm_num

private theorem sqrtWeight_3_0 {U w C r3 z : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hr3 : |r3| ≤ C*U^(3*w+1))
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    : |r3*z| ≤ C^8*U^(3*w+1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(3*w+1/2) = U^(3*w+1)*U^((-1/2:ℝ)) := by
    conv_lhs => rw [show 3*w+1/2 = (3*w+1)+((-1/2:ℝ)) by ring]
    simp only [Real.rpow_add hU]
  calc |r3*z| = |r3| * |z| := by simp only [abs_mul]
       _ ≤ (C*U^(3*w+1))*(C*U^((-1/2:ℝ))) := by gcongr
       _ = C^2*U^(3*w+1/2) := by rw [he]; ring
       _ ≤ _ := by gcongr; norm_num

private theorem sqrtWeight_3_1 {U w C r1 r2 z : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hr1 : |r1| ≤ C*U^(w+1))
    (hr2 : |r2| ≤ C*U^(2*w+1))
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    : |r1*r2*z*z*z| ≤ C^8*U^(3*w+1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(3*w+1/2) = U^(w+1)*U^(2*w+1)*U^((-1/2:ℝ))*U^((-1/2:ℝ))*U^((-1/2:ℝ)) := by
    conv_lhs => rw [show 3*w+1/2 = (w+1)+(2*w+1)+((-1/2:ℝ))+((-1/2:ℝ))+((-1/2:ℝ)) by ring]
    simp only [Real.rpow_add hU]
  calc |r1*r2*z*z*z| = |r1| * |r2| * |z| * |z| * |z| := by simp only [abs_mul]
       _ ≤ (C*U^(w+1))*(C*U^(2*w+1))*(C*U^((-1/2:ℝ)))*(C*U^((-1/2:ℝ)))*(C*U^((-1/2:ℝ))) := by gcongr
       _ = C^5*U^(3*w+1/2) := by rw [he]; ring
       _ ≤ _ := by gcongr; norm_num

private theorem sqrtWeight_3_2 {U w C r1 z : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hr1 : |r1| ≤ C*U^(w+1))
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    : |r1*r1*r1*z*z*z*z*z| ≤ C^8*U^(3*w+1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(3*w+1/2) = U^(w+1)*U^(w+1)*U^(w+1)*U^((-1/2:ℝ))*U^((-1/2:ℝ))*U^((-1/2:ℝ))*U^((-1/2:ℝ))*U^((-1/2:ℝ)) := by
    conv_lhs => rw [show 3*w+1/2 = (w+1)+(w+1)+(w+1)+((-1/2:ℝ))+((-1/2:ℝ))+((-1/2:ℝ))+((-1/2:ℝ))+((-1/2:ℝ)) by ring]
    simp only [Real.rpow_add hU]
  calc |r1*r1*r1*z*z*z*z*z| = |r1| * |r1| * |r1| * |z| * |z| * |z| * |z| * |z| := by simp only [abs_mul]
       _ ≤ (C*U^(w+1))*(C*U^(w+1))*(C*U^(w+1))*(C*U^((-1/2:ℝ)))*(C*U^((-1/2:ℝ)))*(C*U^((-1/2:ℝ)))*(C*U^((-1/2:ℝ)))*(C*U^((-1/2:ℝ))) := by gcongr
       _ = C^8*U^(3*w+1/2) := by rw [he]; ring

private theorem sqrtWeight_total_1 {U w C r1 r2 r3 z : ℝ} (hU : 0 < U) (hC : 1 ≤ C)
    (hr1 : |r1| ≤ C*U^(w+1))
    (hr2 : |r2| ≤ C*U^(2*w+1))
    (hr3 : |r3| ≤ C*U^(3*w+1))
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    : |(1/2:ℝ)*r1*z| ≤ 2*C^8*U^(1*w+1/2) := by
  have hb0 := sqrtWeight_1_0 hU hC hr1 hz
  have ht : |(1/2:ℝ)*r1*z| = (1/2:ℝ)*|r1| * |z| := by simp only [abs_mul]; norm_num
  simp only [abs_mul] at hb0
  have hnonneg : 0 ≤ C^8*U^(1*w+1/2) := by positivity
  try simp only [one_mul] at hnonneg hb0 ⊢
  linarith only [ht,hb0,hnonneg]

private theorem sqrtWeight_total_2 {U w C r1 r2 r3 z : ℝ} (hU : 0 < U) (hC : 1 ≤ C)
    (hr1 : |r1| ≤ C*U^(w+1))
    (hr2 : |r2| ≤ C*U^(2*w+1))
    (hr3 : |r3| ≤ C*U^(3*w+1))
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    : |(1/2:ℝ)*r2*z-(1/4:ℝ)*r1*r1*z*z*z| ≤ 2*C^8*U^(2*w+1/2) := by
  have hb0 := sqrtWeight_2_0 hU hC hr2 hz
  have hb1 := sqrtWeight_2_1 hU hC hr1 hz
  let t0 : ℝ := (1/2:ℝ)*r2*z
  let t1 : ℝ := (1/4:ℝ)*r1*r1*z*z*z
  have ht1 := abs_sub t0 t1
  have ht := ht1
  change |(1/2:ℝ)*r2*z-(1/4:ℝ)*r1*r1*z*z*z| ≤ |(1/2:ℝ)*r2*z|+|(1/4:ℝ)*r1*r1*z*z*z| at ht
  norm_num only [abs_mul] at ht
  simp only [abs_mul] at hb0 hb1
  have hnonneg : 0 ≤ C^8*U^(2*w+1/2) := by positivity
  try simp only [one_mul] at hnonneg hb0 ⊢
  linarith only [ht,hb0,hb1,hnonneg]

private theorem sqrtWeight_total_3 {U w C r1 r2 r3 z : ℝ} (hU : 0 < U) (hC : 1 ≤ C)
    (hr1 : |r1| ≤ C*U^(w+1))
    (hr2 : |r2| ≤ C*U^(2*w+1))
    (hr3 : |r3| ≤ C*U^(3*w+1))
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    : |(1/2:ℝ)*r3*z-(3/4:ℝ)*r1*r2*z*z*z+(3/8:ℝ)*r1*r1*r1*z*z*z*z*z| ≤ 2*C^8*U^(3*w+1/2) := by
  have hb0 := sqrtWeight_3_0 hU hC hr3 hz
  have hb1 := sqrtWeight_3_1 hU hC hr1 hr2 hz
  have hb2 := sqrtWeight_3_2 hU hC hr1 hz
  let t0 : ℝ := (1/2:ℝ)*r3*z
  let t1 : ℝ := (3/4:ℝ)*r1*r2*z*z*z
  let t2 : ℝ := (3/8:ℝ)*r1*r1*r1*z*z*z*z*z
  have ht1 := abs_sub t0 t1
  have ht := (abs_add_le (t0-t1) t2).trans (add_le_add ht1 le_rfl)
  change |(1/2:ℝ)*r3*z-(3/4:ℝ)*r1*r2*z*z*z+(3/8:ℝ)*r1*r1*r1*z*z*z*z*z| ≤ |(1/2:ℝ)*r3*z|+|(3/4:ℝ)*r1*r2*z*z*z|+|(3/8:ℝ)*r1*r1*r1*z*z*z*z*z| at ht
  norm_num only [abs_mul] at ht
  simp only [abs_mul] at hb0 hb1 hb2
  have hnonneg : 0 ≤ C^8*U^(3*w+1/2) := by positivity
  try simp only [one_mul] at hnonneg hb0 ⊢
  linarith only [ht,hb0,hb1,hb2,hnonneg]

/-- Graph node H4-EXT (H4-CHECK L237–246): the first three square
root jet weights are derived from the three radius rows and the positive
radius lower bound. All constants are chosen before the point. -/
theorem h4Ext_sqrt_jet_bounds {a b x U w C : ℝ} {r : ℝ → ℝ}
    (hab : a < b) (hr : ContDiffOn ℝ 3 r (Icc a b))
    (hpos : ∀ y ∈ Icc a b, 0 < r y) (hx : x ∈ Icc a b)
    (hU : 0 < U) (hC : 2 ≤ C) (hrad : U/4 ≤ r x)
    (hr1 : |derivWithin r (Icc a b) x| ≤ C*U^(w+1))
    (hr2 : |iteratedDerivWithin 2 r (Icc a b) x| ≤ C*U^(2*w+1))
    (hr3 : |iteratedDerivWithin 3 r (Icc a b) x| ≤ C*U^(3*w+1)) :
    |derivWithin (fun y => Real.sqrt (r y)) (Icc a b) x| ≤ 2*C^8*U^(w+1/2) ∧
    |iteratedDerivWithin 2 (fun y => Real.sqrt (r y)) (Icc a b) x| ≤ 2*C^8*U^(2*w+1/2) ∧
    |iteratedDerivWithin 3 (fun y => Real.sqrt (r y)) (Icc a b) x| ≤ 2*C^8*U^(3*w+1/2) := by
  have hj := h4Ext_sqrt_jets hab hr hpos hx
  dsimp only at hj
  have hz : |(Real.sqrt (r x))⁻¹| ≤ C*U^(-1/2:ℝ) := by
    simpa only [neg_div] using h4Rii_invSqrt_bound hU hC hrad
  have hC1 : 1 ≤ C := le_trans (by norm_num) hC
  rw [hj.1,hj.2.1,hj.2.2]
  constructor
  · simpa only [one_mul] using sqrtWeight_total_1 hU hC1 hr1 hr2 hr3 hz
  constructor
  · simpa only [pow_succ,pow_zero,mul_one,one_mul,mul_assoc] using sqrtWeight_total_2 hU hC1 hr1 hr2 hr3 hz
  · simpa only [pow_succ,pow_zero,mul_one,one_mul,mul_assoc] using sqrtWeight_total_3 hU hC1 hr1 hr2 hr3 hz
end

-- Extraction of the fourth scalar jet.
section
open Set MeasureTheory Upg277

/-- Graph node H4-RII (H4-CHECK L196–201): the fourth scalar
jet is isolated from the third transport jet by the exact within-domain
Leibniz formula. Only pointwise C4 scalar regularity is used here. -/
theorem h4Rii_fourth_identity {a b x : ℝ} {s f : ℝ → ℝ} (hab : a < b)
    (hx : x ∈ Icc a b) (hs : ContDiffWithinAt ℝ 3 s (Icc a b) x)
    (hf : ContDiffWithinAt ℝ 4 f (Icc a b) x) :
    iteratedDerivWithin 3 (fun v => s v*derivWithin f (Icc a b) v) (Icc a b) x =
      s x*iteratedDerivWithin 4 f (Icc a b) x+
      3*iteratedDerivWithin 1 s (Icc a b) x*iteratedDerivWithin 3 f (Icc a b) x+
      3*iteratedDerivWithin 2 s (Icc a b) x*iteratedDerivWithin 2 f (Icc a b) x+
      iteratedDerivWithin 3 s (Icc a b) x*derivWithin f (Icc a b) x := by
  have hd : ContDiffWithinAt ℝ 3 (derivWithin f (Icc a b)) (Icc a b) x :=
    hf.derivWithin (uniqueDiffOn_Icc hab) (by norm_num) hx
  have hh := iteratedDerivWithin_mul hx (uniqueDiffOn_Icc hab) hs hd
  change iteratedDerivWithin 3 (s*derivWithin f (Icc a b)) (Icc a b) x = _
  rw [hh]
  norm_num [Finset.sum_range_succ,← iteratedDerivWithin_succ',iteratedDerivWithin_one]
end

-- Recovery of fourth-order scalar regularity.
section
open Set

/-- Graph node H4-EXT (H4-CHECK L240–246): the dominated transport
integral supplies one derivative of the second jet of sqrt(r)*phi_V.
This recovers C4 scalar regularity from C3 scalar regularity, including
the one-sided endpoints, without assuming the conclusion. -/
theorem h4Ext_recover_fourth {a b : ℝ} {s f H : ℝ → ℝ}
    (hab : a < b) (hs : ContDiffOn ℝ 3 s (Icc a b))
    (hf : ContDiffOn ℝ 3 f (Icc a b))
    (hpos : ∀ x ∈ Icc a b, 0 < s x)
    (hH : ContinuousOn H (Icc a b))
    (hD : ∀ x ∈ Icc a b,
      HasDerivWithinAt
        (iteratedDerivWithin 2 (fun v => s v*derivWithin f (Icc a b) v) (Icc a b))
        (H x) (Icc a b) x) :
    ContDiffOn ℝ 4 f (Icc a b) ∧
    ContinuousOn (iteratedDerivWithin 4 f (Icc a b)) (Icc a b) ∧
    (∀ x ∈ Icc a b,
      iteratedDerivWithin 4 f (Icc a b) x = (s x)⁻¹*
        (H x-3*iteratedDerivWithin 1 s (Icc a b) x*iteratedDerivWithin 3 f (Icc a b) x-
          3*iteratedDerivWithin 2 s (Icc a b) x*iteratedDerivWithin 2 f (Icc a b) x-
          iteratedDerivWithin 3 s (Icc a b) x*derivWithin f (Icc a b) x)) := by
  let J := Icc a b
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hab
  let G := iteratedDerivWithin 2 (fun v => s v*derivWithin f J v) J
  have hG : ContDiffOn ℝ 1 G J := by
    apply (contDiffOn_one_iff_derivWithin hJ).2
    refine ⟨fun x hx => (hD x hx).differentiableWithinAt,?_⟩
    exact hH.congr (fun x hx => (hD x hx).derivWithin (hJ x hx))
  have hsD : ContDiffOn ℝ 2 (derivWithin s J) J := hs.derivWithin hJ (by norm_num)
  have hfD : ContDiffOn ℝ 2 (derivWithin f J) J := hf.derivWithin hJ (by norm_num)
  have hs1 : ContDiffOn ℝ 1 (iteratedDerivWithin 1 s J) J := by
    simpa only [iteratedDerivWithin_one] using hsD.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hs2 : ContDiffOn ℝ 1 (iteratedDerivWithin 2 s J) J := by
    simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_one,iteratedDerivWithin_zero] using
      hsD.derivWithin hJ (show (1 : WithTop ℕ∞)+1 ≤ 2 by norm_num)
  have hf1 : ContDiffOn ℝ 1 (derivWithin f J) J := hfD.of_le (by norm_num)
  have hf2 : ContDiffOn ℝ 1 (iteratedDerivWithin 2 f J) J := by
    simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_one,iteratedDerivWithin_zero] using
      hfD.derivWithin hJ (show (1 : WithTop ℕ∞)+1 ≤ 2 by norm_num)
  have hL : ContDiffOn ℝ 1
      (fun x => (s x)⁻¹*(G x-
        2*iteratedDerivWithin 1 s J x*iteratedDerivWithin 2 f J x-
        iteratedDerivWithin 2 s J x*derivWithin f J x)) J :=
    ((hs.of_le (by norm_num)).inv (fun x hx => (hpos x hx).ne')).mul
      ((hG.sub ((contDiffOn_const.mul hs1).mul hf2)).sub (hs2.mul hf1))
  have hEq : EqOn (iteratedDerivWithin 3 f J)
      (fun x => (s x)⁻¹*(G x-
        2*iteratedDerivWithin 1 s J x*iteratedDerivWithin 2 f J x-
        iteratedDerivWithin 2 s J x*derivWithin f J x)) J := by
    intro x hx
    have hfD : ContDiffOn ℝ 2 (derivWithin f J) J := hf.derivWithin hJ (by norm_num)
    have hprod := iteratedDerivWithin_mul (n := 2) hx hJ
      ((hs.of_le (by norm_num)) x hx)
      (hfD x hx)
    change G x = _ at hprod
    norm_num [Finset.sum_range_succ,← iteratedDerivWithin_succ',
      iteratedDerivWithin_one] at hprod
    dsimp only [G] at hprod
    change iteratedDerivWithin 3 f J x = _
    field_simp [(hpos x hx).ne']
    dsimp only [G]
    simp only [iteratedDerivWithin_one]
    nlinarith only [hprod]
  have hf4 : ContDiffOn ℝ 4 f J :=
    (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hJ).2
      ⟨hf,hL.congr hEq⟩
  refine ⟨hf4,hf4.continuousOn_iteratedDerivWithin (by norm_num) hJ,?_⟩
  intro x hx
  have htop := h4Rii_fourth_identity hab hx (hs x hx) (hf4 x hx)
  have htopD := (hD x hx).derivWithin (hJ x hx)
  rw [show (3:ℕ) = 2+1 from rfl,iteratedDerivWithin_succ] at htop
  change derivWithin G J x = H x at htopD
  change derivWithin G J x = _ at htop
  rw [htopD] at htop
  field_simp [(hpos x hx).ne']
  nlinarith only [htop]
end

-- Weight bounds for exterior jets.
section
private theorem jetWeight_fourth_0 {U w C z Y : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    (hY : |Y| ≤ C*U^(4*w+1/2))
    : |z*Y| ≤ C^3*U^(4*w) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(4*w) = U^((-1/2:ℝ))*U^(4*w+1/2) := by
    conv_lhs => rw [show 4*w = ((-1/2:ℝ))+(4*w+1/2) by ring]
    simp only [Real.rpow_add hU]
  calc |z*Y| = |z| * |Y| := by simp only [abs_mul]
       _ ≤ (C*U^((-1/2:ℝ)))*(C*U^(4*w+1/2)) := by gcongr
       _ = C^2*U^(4*w) := by rw [he]; ring
       _ ≤ _ := by gcongr; norm_num

private theorem jetWeight_fourth_1 {U w C z s1 p3 : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    (hs1 : |s1| ≤ C*U^(w+1/2))
    (hp3 : |p3| ≤ C*U^(3*w))
    : |z*s1*p3| ≤ C^3*U^(4*w) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(4*w) = U^((-1/2:ℝ))*U^(w+1/2)*U^(3*w) := by
    conv_lhs => rw [show 4*w = ((-1/2:ℝ))+(w+1/2)+(3*w) by ring]
    simp only [Real.rpow_add hU]
  calc |z*s1*p3| = |z| * |s1| * |p3| := by simp only [abs_mul]
       _ ≤ (C*U^((-1/2:ℝ)))*(C*U^(w+1/2))*(C*U^(3*w)) := by gcongr
       _ = C^3*U^(4*w) := by rw [he]; ring

private theorem jetWeight_fourth_2 {U w C z s2 p2 : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    (hs2 : |s2| ≤ C*U^(2*w+1/2))
    (hp2 : |p2| ≤ C*U^(2*w))
    : |z*s2*p2| ≤ C^3*U^(4*w) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(4*w) = U^((-1/2:ℝ))*U^(2*w+1/2)*U^(2*w) := by
    conv_lhs => rw [show 4*w = ((-1/2:ℝ))+(2*w+1/2)+(2*w) by ring]
    simp only [Real.rpow_add hU]
  calc |z*s2*p2| = |z| * |s2| * |p2| := by simp only [abs_mul]
       _ ≤ (C*U^((-1/2:ℝ)))*(C*U^(2*w+1/2))*(C*U^(2*w)) := by gcongr
       _ = C^3*U^(4*w) := by rw [he]; ring

private theorem jetWeight_fourth_3 {U w C z s3 p1 : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    (hs3 : |s3| ≤ C*U^(3*w+1/2))
    (hp1 : |p1| ≤ C*U^(w))
    : |z*s3*p1| ≤ C^3*U^(4*w) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(4*w) = U^((-1/2:ℝ))*U^(3*w+1/2)*U^(w) := by
    conv_lhs => rw [show 4*w = ((-1/2:ℝ))+(3*w+1/2)+(w) by ring]
    simp only [Real.rpow_add hU]
  calc |z*s3*p1| = |z| * |s3| * |p1| := by simp only [abs_mul]
       _ ≤ (C*U^((-1/2:ℝ)))*(C*U^(3*w+1/2))*(C*U^(w)) := by gcongr
       _ = C^3*U^(4*w) := by rw [he]; ring

/-- Graph node H4-EXT (H4-CHECK L237–246): the fourth transport
jet has the printed weight after multiplying the derived source rows.
For the fourth jet, Y is the differentiated transport integral and z is
the inverse positive square root. For the second jet this gives the
positive power that forces the trace at u=0 to vanish. -/
theorem h4Ext_fourth_jet_weight {U w C z Y s1 s2 s3 p1 p2 p3 : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    (hY : |Y| ≤ C*U^(4*w+1/2))
    (hs1 : |s1| ≤ C*U^(w+1/2))
    (hs2 : |s2| ≤ C*U^(2*w+1/2))
    (hs3 : |s3| ≤ C*U^(3*w+1/2))
    (hp1 : |p1| ≤ C*U^(w))
    (hp2 : |p2| ≤ C*U^(2*w))
    (hp3 : |p3| ≤ C*U^(3*w))
    : |1*z*Y-3*z*s1*p3-3*z*s2*p2-1*z*s3*p1| ≤ 8*C^3*U^(4*w) := by
  have hb0 := jetWeight_fourth_0 hU hC hz hY
  have hb1 := jetWeight_fourth_1 hU hC hz hs1 hp3
  have hb2 := jetWeight_fourth_2 hU hC hz hs2 hp2
  have hb3 := jetWeight_fourth_3 hU hC hz hs3 hp1
  let t0 : ℝ := 1*z*Y
  let t1 : ℝ := 3*z*s1*p3
  let t2 : ℝ := 3*z*s2*p2
  let t3 : ℝ := 1*z*s3*p1
  have ht0 : |t0| ≤ |t0| := le_rfl
  have ht1 : |t0-t1| ≤ |t0|+|t1| :=
    (abs_sub (t0) t1).trans (add_le_add ht0 le_rfl)
  have ht2 : |t0-t1-t2| ≤ |t0|+|t1|+|t2| :=
    (abs_sub (t0-t1) t2).trans (add_le_add ht1 le_rfl)
  have ht3 : |t0-t1-t2-t3| ≤ |t0|+|t1|+|t2|+|t3| :=
    (abs_sub (t0-t1-t2) t3).trans (add_le_add ht2 le_rfl)
  have hh : |1*z*Y-3*z*s1*p3-3*z*s2*p2-1*z*s3*p1| ≤ |1*z*Y|+|3*z*s1*p3|+|3*z*s2*p2|+|1*z*s3*p1| := ht3
  norm_num [abs_mul] at hh hb0 hb1 hb2 hb3
  simp only [one_mul]
  linarith only [hh,hb0,hb1,hb2,hb3]

private theorem jetWeight_second_0 {U w C s p3 : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hs : |s| ≤ C*U^((1/2:ℝ)))
    (hp3 : |p3| ≤ C*U^(3*w))
    : |s*p3| ≤ C^2*U^(3*w+1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(3*w+1/2) = U^((1/2:ℝ))*U^(3*w) := by
    conv_lhs => rw [show 3*w+1/2 = ((1/2:ℝ))+(3*w) by ring]
    simp only [Real.rpow_add hU]
  calc |s*p3| = |s| * |p3| := by simp only [abs_mul]
       _ ≤ (C*U^((1/2:ℝ)))*(C*U^(3*w)) := by gcongr
       _ = C^2*U^(3*w+1/2) := by rw [he]; ring

private theorem jetWeight_second_1 {U w C s1 p2 : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hs1 : |s1| ≤ C*U^(w+1/2))
    (hp2 : |p2| ≤ C*U^(2*w))
    : |s1*p2| ≤ C^2*U^(3*w+1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(3*w+1/2) = U^(w+1/2)*U^(2*w) := by
    conv_lhs => rw [show 3*w+1/2 = (w+1/2)+(2*w) by ring]
    simp only [Real.rpow_add hU]
  calc |s1*p2| = |s1| * |p2| := by simp only [abs_mul]
       _ ≤ (C*U^(w+1/2))*(C*U^(2*w)) := by gcongr
       _ = C^2*U^(3*w+1/2) := by rw [he]; ring

private theorem jetWeight_second_2 {U w C s2 p1 : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hs2 : |s2| ≤ C*U^(2*w+1/2))
    (hp1 : |p1| ≤ C*U^(w))
    : |s2*p1| ≤ C^2*U^(3*w+1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(3*w+1/2) = U^(2*w+1/2)*U^(w) := by
    conv_lhs => rw [show 3*w+1/2 = (2*w+1/2)+(w) by ring]
    simp only [Real.rpow_add hU]
  calc |s2*p1| = |s2| * |p1| := by simp only [abs_mul]
       _ ≤ (C*U^(2*w+1/2))*(C*U^(w)) := by gcongr
       _ = C^2*U^(3*w+1/2) := by rw [he]; ring

/-- Graph node H4-EXT (H4-CHECK L237–246): the second transport
jet has the printed weight after multiplying the derived source rows.
For the fourth jet, Y is the differentiated transport integral and z is
the inverse positive square root. For the second jet this gives the
positive power that forces the trace at u=0 to vanish. -/
theorem h4Ext_second_jet_weight {U w C s s1 s2 p1 p2 p3 : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hs : |s| ≤ C*U^((1/2:ℝ)))
    (hs1 : |s1| ≤ C*U^(w+1/2))
    (hs2 : |s2| ≤ C*U^(2*w+1/2))
    (hp1 : |p1| ≤ C*U^(w))
    (hp2 : |p2| ≤ C*U^(2*w))
    (hp3 : |p3| ≤ C*U^(3*w))
    : |1*s*p3+2*s1*p2+1*s2*p1| ≤ 4*C^2*U^(3*w+1/2) := by
  have hb0 := jetWeight_second_0 hU hC hs hp3
  have hb1 := jetWeight_second_1 hU hC hs1 hp2
  have hb2 := jetWeight_second_2 hU hC hs2 hp1
  let t0 : ℝ := 1*s*p3
  let t1 : ℝ := 2*s1*p2
  let t2 : ℝ := 1*s2*p1
  have ht0 : |t0| ≤ |t0| := le_rfl
  have ht1 : |t0+t1| ≤ |t0|+|t1| :=
    (abs_add_le (t0) t1).trans (add_le_add ht0 le_rfl)
  have ht2 : |t0+t1+t2| ≤ |t0|+|t1|+|t2| :=
    (abs_add_le (t0+t1) t2).trans (add_le_add ht1 le_rfl)
  have hh : |1*s*p3+2*s1*p2+1*s2*p1| ≤ |1*s*p3|+|2*s1*p2|+|1*s2*p1| := ht2
  norm_num [abs_mul] at hh hb0 hb1 hb2
  simp only [one_mul]
  linarith only [hh,hb0,hb1,hb2]
end

-- Weight bounds for exterior traces.
section
open Set B0.Hyp51

/-- Graph node H4-EXT (H4-CHECK L237–239): the undifferentiated
square root has its source weight from r<=C U. -/
theorem h4Ext_sqrt_size {r U C : ℝ} (hU : 0 < U) (hC : 1 ≤ C)
    (hr : 0 < r) (hbound : r ≤ C*U) :
    |Real.sqrt r| ≤ C*U^(1/2:ℝ) := by
  rw [abs_of_pos (Real.sqrt_pos.mpr hr),← Real.sqrt_eq_rpow]
  apply (Real.sqrt_le_iff).mpr
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  refine ⟨by positivity,?_⟩
  have hc2 : C ≤ C^2 := by nlinarith only [mul_nonneg hC0 (sub_nonneg.mpr hC)]
  have hh := mul_le_mul_of_nonneg_right hc2 hU.le
  rw [mul_pow,Real.sq_sqrt hU.le]
  exact hbound.trans hh

/-- Graph node H4-EXT (H4-CHECK L237–239): the actual second
transport jet is bounded by U^(3w+1/2), derived from the scalar/radius
rows at k=3. In particular the vanishing trace is not an input. -/
theorem h4Ext_second_transport_bound_of_inputs {Q : Rectangle} {Λ a b U w C : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hab : a < b) (hJ : Q.J = Icc a b)
    (hsol : IsDoubleNullSolution 3 Λ Q.domain Ω r φ)
    (hr : ∀ q ∈ Q.domain, 0 < r q) {p : ℝ × ℝ} (hp : p ∈ Q.domain)
    (hU : 0 < U) (hC : 2 ≤ C)
    (hB0IN51_lower : U/4 ≤ r p) (hB0IN51_upper : r p ≤ C*U)
    (hr1 : |v Q 1 r p| ≤ C*U^(w+1))
    (hr2 : |v Q 2 r p| ≤ C*U^(2*w+1))
    (hr3 : |v Q 3 r p| ≤ C*U^(3*w+1))
    (hp1 : |v Q 1 φ p| ≤ C*U^w)
    (hp2 : |v Q 2 φ p| ≤ C*U^(2*w))
    (hp3 : |v Q 3 φ p| ≤ C*U^(3*w)) :
    |v Q 2 (fun q => Real.sqrt (r q)*partialV Q.domain φ q) p| ≤
      4*(2*C^8)^2*U^(3*w+1/2) := by
  let R := fun v => r (p.1,v)
  let f := fun v => φ (p.1,v)
  let s := fun v => Real.sqrt (R v)
  have hp' : p.2 ∈ Icc a b := hJ ▸ hp.2
  have hmap : MapsTo (fun v => (p.1,v)) (Icc a b) Q.domain := by
    intro v hv
    exact ⟨hp.1,hJ.symm ▸ hv⟩
  have hR : ContDiffOn ℝ 3 R (Icc a b) :=
    (hsol.2.2.2.1.of_le (by norm_num)).comp
      (contDiffOn_const.prodMk contDiffOn_id) hmap
  have hf : ContDiffOn ℝ 3 f (Icc a b) :=
    hsol.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hmap
  have hRpos : ∀ v ∈ Icc a b, 0 < R v := fun v hv => hr _ (hmap hv)
  have hC1 : 1 ≤ C := le_trans (by norm_num) hC
  have hc8 : C ≤ C^8 := by
    simpa only [pow_one] using pow_le_pow_right₀ hC1 (by norm_num : (1:ℕ) ≤ 8)
  have hC0 : 0 ≤ C := le_trans zero_le_one hC1
  have hC8 : C ≤ 2*C^8 := hc8.trans (by nlinarith only [pow_nonneg hC0 8])
  have hbig : 1 ≤ 2*C^8 := hC1.trans hC8
  have hrj (j : ℕ) (hj : j ≤ 3) :
      iteratedDerivWithin j R (Icc a b) p.2 = v Q j r p := by
    simpa only [R,hJ,Prod.mk.eta] using
      h4Glue_slice_jets (k := 3) (hsol.2.2.2.1.of_le (by norm_num)) hp.1 j hj hp.2
  have hpj (j : ℕ) (hj : j ≤ 3) :
      iteratedDerivWithin j f (Icc a b) p.2 = v Q j φ p := by
    simpa only [f,hJ,Prod.mk.eta] using
      h4Glue_slice_jets (k := 3) hsol.2.2.2.2.1 hp.1 j hj hp.2
  have hsjet := h4Ext_sqrt_jet_bounds hab hR hRpos hp' hU hC hB0IN51_lower
    (by rw [← iteratedDerivWithin_one,hrj 1 (by omega)]; exact hr1)
    ((hrj 2 (by omega)) ▸ hr2) ((hrj 3 le_rfl) ▸ hr3)
  have hssize : |s p.2| ≤ (2*C^8)*U^(1/2:ℝ) :=
    (h4Ext_sqrt_size hU hC1 (hr p hp) hB0IN51_upper).trans
      (mul_le_mul_of_nonneg_right hC8 (by positivity))
  have hsf : ContDiffOn ℝ 2 (derivWithin f (Icc a b)) (Icc a b) :=
    hf.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  have hs : ContDiffOn ℝ 3 s (Icc a b) := hR.sqrt (fun v hv => (hRpos v hv).ne')
  have hid := iteratedDerivWithin_mul (n := 2) hp' (uniqueDiffOn_Icc hab)
    ((hs.of_le (by norm_num)) p.2 hp') (hsf p.2 hp')
  norm_num [Finset.sum_range_succ,← iteratedDerivWithin_succ',iteratedDerivWithin_one] at hid
  have ht := h4Ext_second_transport_trace hsol hr hp.1 hp.2
  simp only [hJ] at ht
  rw [ht]
  change |iteratedDerivWithin 2 (s*derivWithin f (Icc a b)) (Icc a b) p.2| ≤ _
  rw [hid]
  have hh := h4Ext_second_jet_weight hU hbig hssize hsjet.1 hsjet.2.1
    (((hpj 1 (by omega)) ▸ hp1).trans (mul_le_mul_of_nonneg_right hC8 (by positivity)))
    (((hpj 2 (by omega)) ▸ hp2).trans (mul_le_mul_of_nonneg_right hC8 (by positivity)))
    (((hpj 3 le_rfl) ▸ hp3).trans (mul_le_mul_of_nonneg_right hC8 (by positivity)))
  simpa only [one_mul,iteratedDerivWithin_one] using hh
end

end CriticalCollapse.C3Fwd
