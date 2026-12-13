module

public import CriticalCollapse.Proofs.Rij276.SqrtCalculus
public import CriticalCollapse.Proofs.Rij276.Forcing
public import CriticalCollapse.Proofs.Cont180.DnAlgebra3

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull GarfExact Cont180

/-- C2PHI-I L301–307, equation (2.2.1): the incoming coefficient P
of the scalar forcing F=-P*phi_G,v+Q*phi_G,u. -/
noncomputable def scalarP (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (r p-radius p)/(2*radius p)+(partialU D r p+1/2)

/-- C2PHI-I L301–307, equation (2.2.1): the outgoing coefficient Q
of the scalar forcing, called Q_F in RI-GAPS-B to distinguish the lapse source. -/
noncomputable def scalarQ (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (r p-radius p)/(2*radius p)-(partialV D r p-1/2)

/-- Graph node C2PHI-MAIN, E5 coefficient formulas
(C2PHI-I L303–315): both differentiated coefficients, at positive
background radius, using the frozen within-domain derivatives. -/
theorem c2phiMain_coefficientDerivatives {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hR : radius p ≠ 0)
    (hcl : p ∈ closure (interior D)) :
    partialV D (scalarP D r) p =
      (partialV D r p-1/2)/(2*radius p)-(r p-radius p)/(4*(radius p)^2)+
        partialU D (partialV D r) p ∧
    partialV D (scalarQ D r) p =
      (partialV D r p-1/2)/(2*radius p)-(r p-radius p)/(4*(radius p)^2)-
        partialV D (partialV D r) p := by
  have hr2 : ContDiffOn ℝ 2 r D := hr.of_le (by norm_num)
  have dr := hr.differentiableOn (by norm_num) p hp
  have drG := (garfExact_radius_jet p).hasFDerivWithinAt (s := D) |>.differentiableWithinAt
  have eru : partialV D radius p = 1/2 := by
    simpa [Jet] using partialV_eq_of_hasFDerivWithinAt
      (garfExact_radius_jet p).hasFDerivWithinAt (hD p hp)
  have dru := differentiableWithinAt_partialU hr2 hD hp
  have drv := differentiableWithinAt_partialV hr2 hD hp
  let H := fun q => (r q-radius q)/(2*radius q)
  have dH : DifferentiableWithinAt ℝ H D p :=
    dwa_div (dr.sub drG) (drG.const_mul 2) (mul_ne_zero (by norm_num) hR)
  have eH : partialV D H p = (partialV D r p-1/2)/(2*radius p)-(r p-radius p)/(4*(radius p)^2) := by
    have hd := partialV_div' (hD p hp) (mul_ne_zero (by norm_num) hR)
      (dr.sub drG) (drG.const_mul 2)
    simp only [Pi.sub_def] at hd
    rw [show H = (fun q => (r q-radius q)/(2*radius q)) from rfl,hd,
      partialV_sub (hD p hp) dr drG,GT03.partialV_const_mul 2 (hD p hp) drG,eru]
    field_simp
    ring
  constructor
  · change partialV D (fun q => H q+(partialU D r q+1/2)) p = _
    rw [partialV_add (hD p hp) dH (dru.add_const (1/2)),partialV_add_const,eH,
      ← partialU_partialV_comm hr2 hD hp hcl]
  · change partialV D (fun q => H q-(partialV D r q-1/2)) p = _
    have ec : (fun q => H q-(partialV D r q-1/2)) =
        (fun q => H q-(partialV D r q+(-(1/2):ℝ))) := by
      funext q
      ring
    rw [ec,partialV_sub (hD p hp) dH (drv.add_const (-(1/2))),partialV_add_const,eH]

end CriticalCollapse.Ria279
