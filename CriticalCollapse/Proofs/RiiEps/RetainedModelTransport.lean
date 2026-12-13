module

public import CriticalCollapse.Proofs.RiiEps.FirstStripBondiOperators
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set Gt36 BdBondi

private theorem partial_quotient {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    {p v : ℝ × ℝ} (hD : UniqueDiffWithinAt ℝ D p)
    (df : DifferentiableWithinAt ℝ f D p)
    (dg : DifferentiableWithinAt ℝ g D p) (hg : g p ≠ 0) :
    fderivWithin ℝ (fun z => f z/g z) D p v =
      (fderivWithin ℝ f D p v*g p-f p*fderivWithin ℝ g D p v)/(g p)^2 := by
  have hi := (hasFDerivAt_inv' hg).comp_hasFDerivWithinAt p dg.hasFDerivWithinAt
  have hd := (df.hasFDerivWithinAt.mul hi).fderivWithin hD
  have he := congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ => T v) hd
  change (fderivWithin ℝ (fun z => f z*(g z)⁻¹) D p) v = _ at he
  simp only [Function.comp_apply, add_apply, smul_apply, ContinuousLinearMap.coe_comp,
    neg_apply, ContinuousLinearMap.mulLeftRight_apply, smul_eq_mul] at he
  rw [show (fun z => f z/g z) = (fun z => f z*(g z)⁻¹) by
    funext z
    exact div_eq_mul_inv _ _, he]
  field_simp [hg]
  ring

private theorem radial_quotient {D : Set (ℝ × ℝ)} {r f g : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hD : UniqueDiffWithinAt ℝ D p)
    (df : DifferentiableWithinAt ℝ f D p)
    (dg : DifferentiableWithinAt ℝ g D p) (hg : g p ≠ 0) (hr : partialV D r p ≠ 0) :
    radial D r (fun z => f z/g z) p =
      (radial D r f p*g p-f p*radial D r g p)/(g p)^2 := by
  unfold radial
  rw [show partialV D (fun z => f z/g z) p =
    (partialV D f p*g p-f p*partialV D g p)/(g p)^2 from partial_quotient hD df dg hg]
  field_simp [hg,hr]

private theorem incoming_radial_commutator {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hclosed : D ⊆ closure (interior D))
    (hf : ContDiffOn ℝ 2 f D) (hr : ContDiffOn ℝ 2 r D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hV : partialV D r p ≠ 0) :
    partialU D (radial D r f) p = radial D r (partialU D f) p -
      partialU D (partialV D r) p/partialV D r p*radial D r f p := by
  have dq := (Calc.contDiffOn_partialV hD (n := 1) hf).differentiableOn one_ne_zero p hp
  have dr := (Calc.contDiffOn_partialV hD (n := 1) hr).differentiableOn one_ne_zero p hp
  unfold radial
  rw [show partialU D (fun z => partialV D f z/partialV D r z) p =
    (partialU D (partialV D f) p*partialV D r p-
      partialV D f p*partialU D (partialV D r) p)/(partialV D r p)^2 from
      partial_quotient (hD p hp) dq dr hV,
    Calc.partialV_partialU_comm hD hclosed hf hp]
  field_simp [hV]

/-- RIIE1-D2SHARP (RR-O2 §8.2), the second radial scalar equation in
the source double-null fields. The commutator with the incoming partial
contributes the second half of the lapse coefficient. -/
theorem second_radial_scalar_model_transport
    {L : ℝ} {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 L D O r phi)
    (hclosed : D ⊆ closure (interior D))
    (hV : ∀ p ∈ D, 0 < partialV D r p)
    {p : ℝ × ℝ} (hp : p ∈ D) (hr : 0 < r p) :
    let R := radial D r
    let G := bondiGamma D O r
    let P := R phi
    let Q := R P
    let N := partialU D phi
    let ru := partialU D r
    partialU D Q p =
      -(ru p/(2*r p)+L*G p*r p)*Q p
      -(3*L/4)*G p*P p-(L/2)*G p*r p^2*P p^3
      +3*(ru p*P p+N p)/(4*r p^2) := by
  intro R G P Q N ru
  have hD := hsol.2.1
  have hR := hsol.2.2.2.1
  have hPhi := hsol.2.2.2.2.1
  have hP : ContDiffOn ℝ 2 P D := radial_operator_contDiffOn hD
    (hR.of_le (by norm_num)) hPhi (fun z hz => (hV z hz).ne')
  have hG : ContDiffOn ℝ 3 G D := hsol.2.2.1.div
    (Calc.contDiffOn_partialV hD hR) (fun z hz => (hV z hz).ne')
  have hru : ContDiffOn ℝ 3 ru D := Calc.contDiffOn_partialU hD hR
  have hN : ContDiffOn ℝ 2 N D := Calc.contDiffOn_partialU hD hPhi
  have hr0 := hr.ne'
  have hv0 := (hV p hp).ne'
  have dP := hP.differentiableOn (by norm_num) p hp
  have dr := hR.differentiableOn (by norm_num) p hp
  have dG := hG.differentiableOn (by norm_num) p hp
  have dru := hru.differentiableOn (by norm_num) p hp
  have dN := hN.differentiableOn (by norm_num) p hp
  have hRv (z : ℝ × ℝ) (hz : z ∈ D) :
      partialU D (partialV D r) z = (L/2)*G z*r z*partialV D r z := by
    have h := (hsol.2.2.2.2.2.2 z hz).2.1
    change 2*partialU D (partialV D r) z = L*O z*r z at h
    change _ = (L/2)*(O z/partialV D r z)*r z*partialV D r z
    field_simp [(hV z hz).ne']
    linarith only [h]
  let rhs := fun z => (-L/2)*(G z*r z*P z)+(-1/2)*((ru z*P z+N z)/r z)
  have hP1 (z : ℝ × ℝ) (hz : z ∈ D) (hrz : 0 < r z) : partialU D P z = rhs z := by
    have h := (hsol.2.2.2.2.2.2 z hz).1
    change 2*r z*partialU D (partialV D phi) z =
      -(ru z*partialV D phi z)-partialV D r z*N z at h
    have dq := (Calc.contDiffOn_partialV hD (n := 2) hPhi).differentiableOn
      (by norm_num) z hz
    have dvr := (Calc.contDiffOn_partialV hD (n := 3) hR).differentiableOn
      (by norm_num) z hz
    change partialU D (fun z => partialV D phi z/partialV D r z) z = _
    rw [show partialU D (fun w => partialV D phi w/partialV D r w) z =
      (partialU D (partialV D phi) z*partialV D r z-
        partialV D phi z*partialU D (partialV D r) z)/(partialV D r z)^2 from
      partial_quotient (hD z hz) dq dvr (hV z hz).ne', hRv z hz]
    change _ = (-L/2)*(G z*r z*(partialV D phi z/partialV D r z))+
      (-1/2)*((ru z*(partialV D phi z/partialV D r z)+N z)/r z)
    field_simp [(hV z hz).ne',hrz.ne']
    linear_combination h
  obtain ⟨hG1,_,_,_,hN1⟩ := first_strip_bondi_operator_identities hsol hclosed hV hp hr0
  change R G p = G p*r p*P p^2 at hG1
  change R N p = (-2*ru p)*P p*(r p)⁻¹/4-N p*(r p)⁻¹/2 at hN1
  have hru1 : R ru p = (L/2)*G p*r p := by
    change partialV D (partialU D r) p/partialV D r p = _
    rw [Calc.partialV_partialU_comm hD hclosed (hR.of_le (by norm_num)) hp, hRv p hp]
    field_simp [hv0]
  have hRad : R r p = 1 := div_self hv0
  have hcomm := incoming_radial_commutator hD hclosed hP (hR.of_le (by norm_num)) hp hv0
  change partialU D Q p = R (partialU D P) p-
    partialU D (partialV D r) p/partialV D r p*Q p at hcomm
  dsimp only [R] at hcomm hG1 hN1 hru1 hRad
  have hevent : partialU D P =ᶠ[nhdsWithin p D] rhs := by
    have hpos : ∀ᶠ z in nhdsWithin p D, 0 < r z :=
      (hR.continuousOn p hp).eventually (lt_mem_nhds hr)
    filter_upwards [self_mem_nhdsWithin,hpos] with z hz hrz
    exact hP1 z hz hrz
  have heq : radial D r (partialU D P) p = radial D r rhs p := by
    unfold radial partialV
    rw [hevent.fderivWithin_eq_of_mem hp]
  rw [hcomm,heq,hRv p hp]
  dsimp only [rhs]
  have dProd : DifferentiableWithinAt ℝ (fun z => G z*r z*P z) D p :=
    (dG.mul dr).mul dP
  have dSum : DifferentiableWithinAt ℝ (fun z => ru z*P z+N z) D p :=
    (dru.mul dP).add dN
  have dQuot : DifferentiableWithinAt ℝ (fun z => (ru z*P z+N z)/r z) D p :=
    by
      rw [show (fun z => (ru z*P z+N z)/r z) = (fun z => ru z*P z+N z)*r⁻¹ by
        funext z
        exact div_eq_mul_inv _ _]
      exact dSum.mul (dr.inv hr0)
  rw [radial_add (f := fun z => (-L/2)*(G z*r z*P z))
      (g := fun z => (-1/2)*((ru z*P z+N z)/r z)) (hD p hp)
      (dProd.const_mul _) (dQuot.const_mul _),
    radial_const_mul (f := fun z => G z*r z*P z) _ (hD p hp) dProd,
    radial_const_mul (f := fun z => (ru z*P z+N z)/r z) _ (hD p hp)
      dQuot,
    radial_mul (f := fun z => G z*r z) (g := P) (hD p hp) (dG.mul dr) dP,
    radial_mul (f := G) (g := r) (hD p hp) dG dr,
    radial_quotient (f := fun z => ru z*P z+N z) (g := r)
      (hD p hp) dSum dr hr0 hv0,
    radial_add (f := fun z => ru z*P z) (g := N) (hD p hp) (dru.mul dP) dN,
    radial_mul (f := ru) (g := P) (hD p hp) dru dP]
  change (-L/2)*((R G p*r p+G p*R r p)*P p+G p*r p*Q p)+
    (-1/2)*(((R ru p*P p+ru p*Q p+R N p)*r p-(ru p*P p+N p)*R r p)/(r p)^2)
    - ((L/2)*G p*r p*partialV D r p)/partialV D r p*Q p = _
  dsimp only [R]
  rw [hG1,hru1,hN1,hRad]
  field_simp [hr0,hv0]
  ring

end CriticalCollapse.RiiEps
