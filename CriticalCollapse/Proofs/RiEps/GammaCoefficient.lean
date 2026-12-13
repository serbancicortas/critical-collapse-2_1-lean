module

public import CriticalCollapse.Proofs.Cont180.DnAlgebra2

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-BCU ( §4, S_u): the within-domain
u derivative of the source coefficient S=r a^2/p. -/
theorem gammaCoefficient_partialU
    {D : Set (ℝ × ℝ)} {r a P : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hD : UniqueDiffWithinAt ℝ D q)
    (dr : DifferentiableWithinAt ℝ r D q) (da : DifferentiableWithinAt ℝ a D q)
    (dP : DifferentiableWithinAt ℝ P D q) (hP : P q ≠ 0) :
    partialU D (fun t => r t*(a t)^2/P t) q =
      (partialU D r q*(a q)^2 + 2*r q*a q*partialU D a q)/P q -
        r q*(a q)^2*partialU D P q/(P q)^2 := by
  rw [Cont180.partialU_div' (f := fun t => r t*(a t)^2) (g := P)
      hD hP (dr.mul (da.pow 2)) dP,
    partialU_mul (f := r) (g := fun t => (a t)^2) hD dr (da.pow 2),
    partialU_sq hD da]
  field_simp

/-- Graph node RIE-BCU ( §4, S_uv): the missing
mixed coefficient identity, derived from actual within-domain derivatives
and finite C3 regularity. The cancellation of k a^2/p is proved algebraically;
no mixed-coefficient identity is assumed. -/
theorem gammaCoefficient_partialV_partialU
    {D : Set (ℝ × ℝ)} {r phi : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hclosure : D ⊆ closure (interior D))
    (hr : ContDiffOn ℝ 3 r D) (hphi : ContDiffOn ℝ 3 phi D)
    (hP : ∀ q ∈ D, partialV D r q ≠ 0) {z : ℝ × ℝ} (hz : z ∈ D) :
    let P := partialV D r
    let Q := partialU D r
    let a := partialV D phi
    let b := partialU D a
    let c := partialV D a
    let d := partialV D b
    let h := partialV D P
    let k := partialU D P
    let ell := partialV D k
    partialV D (partialU D (fun t => r t*(a t)^2/P t)) z =
      2*Q z*a z*c z/P z - Q z*(a z)^2*h z/(P z)^2 + 2*a z*b z +
      2*r z*(c z*b z+a z*d z)/P z - 2*r z*a z*b z*h z/(P z)^2 -
      2*r z*a z*c z*k z/(P z)^2 - r z*(a z)^2*ell z/(P z)^2 +
      2*r z*(a z)^2*k z*h z/(P z)^3 := by
  dsimp only
  let P := partialV D r
  let Q := partialU D r
  let a := partialV D phi
  let b := partialU D a
  let k := partialU D P
  have hr2 : ContDiffOn ℝ 2 r D := hr.of_le (by norm_num)
  have hP2 : ContDiffOn ℝ 2 P D := contDiffOn_partialV (n := 2) (hr.of_le (by norm_num)) hD
  have ha2 : ContDiffOn ℝ 2 a D := contDiffOn_partialV (n := 2) (hphi.of_le (by norm_num)) hD
  have dr := (hr.differentiableOn (by norm_num)) z hz
  have dP := (hP2.differentiableOn (by norm_num)) z hz
  have da := (ha2.differentiableOn (by norm_num)) z hz
  have dQ := differentiableWithinAt_partialU hr2 hD hz
  have db := differentiableWithinAt_partialU ha2 hD hz
  have dk := differentiableWithinAt_partialU hP2 hD hz
  have hPn : P z ≠ 0 := hP z hz
  have hQv : partialV D Q z = k z :=
    (partialU_partialV_comm hr2 hD hz (hclosure hz)).symm
  have hfirst : EqOn (partialU D (fun t => r t*(a t)^2/P t))
      (fun t => (Q t*(a t)^2+2*r t*a t*b t)/P t - r t*(a t)^2*k t/(P t)^2) D := by
    intro t ht
    exact gammaCoefficient_partialU (hD t ht)
      ((hr.differentiableOn (by norm_num)) t ht)
      ((ha2.differentiableOn (by norm_num)) t ht)
      ((hP2.differentiableOn (by norm_num)) t ht) (hP t ht)
  have dn1 : DifferentiableWithinAt ℝ (fun t => Q t*(a t)^2+2*r t*a t*b t) D z :=
    (dQ.mul (da.pow 2)).add (((dr.const_mul 2).mul da).mul db)
  have dn2 : DifferentiableWithinAt ℝ (fun t => r t*(a t)^2*k t) D z :=
    (dr.mul (da.pow 2)).mul dk
  have hn1 := partialV_eq_of_hasFDerivWithinAt
    (((dQ.hasFDerivWithinAt.mul (da.hasFDerivWithinAt.pow 2)).add
      (((dr.hasFDerivWithinAt.const_mul 2).mul da.hasFDerivWithinAt).mul db.hasFDerivWithinAt)))
    (hD z hz)
  have hn2 := partialV_eq_of_hasFDerivWithinAt
    ((dr.hasFDerivWithinAt.mul (da.hasFDerivWithinAt.pow 2)).mul dk.hasFDerivWithinAt)
    (hD z hz)
  simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Pi.mul_apply, pow_one,
    Nat.reduceSub] at hn1 hn2
  change partialV D (fun t => Q t*(a t)^2+2*r t*a t*b t) z = _ at hn1
  change partialV D (fun t => r t*(a t)^2*k t) z = _ at hn2
  rw [partialV_congr hfirst hz,
    partialV_sub (f := fun t => (Q t*(a t)^2+2*r t*a t*b t)/P t)
      (g := fun t => r t*(a t)^2*k t/(P t)^2) (hD z hz)
      (Cont180.dwa_div dn1 dP hPn) (Cont180.dwa_div dn2 (dP.pow 2) (pow_ne_zero 2 hPn)),
    Cont180.partialV_div' (hD z hz) hPn dn1 dP,
    Cont180.partialV_div' (g := fun t => (P t)^2)
      (hD z hz) (pow_ne_zero 2 hPn) dn2 (dP.pow 2),
    hn1, hn2, partialV_sq (hD z hz) dP]
  simp only [P, Q, a, b, k, partialV] at hQv hPn ⊢
  rw [hQv]
  field_simp
  ring

end CriticalCollapse.RiEps
