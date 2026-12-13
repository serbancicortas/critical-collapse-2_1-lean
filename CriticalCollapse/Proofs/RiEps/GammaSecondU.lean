module

public import CriticalCollapse.Proofs.RiEps.GammaCoefficient

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-HU ( §3, U11 completion):
the full S_uu expansion follows from finite C3 regularity and the frozen
within-domain product and quotient rules. No commuted identity is assumed. -/
theorem gammaCoefficient_secondU
    {D : Set (ℝ × ℝ)} {r phi : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D)
    (hphi : ContDiffOn ℝ 3 phi D)
    (hP : ∀ q ∈ D, partialV D r q ≠ 0) {z : ℝ × ℝ} (hz : z ∈ D) :
    let P := partialV D r
    let Q := partialU D r
    let a := partialV D phi
    let b := partialU D a
    let k := partialU D P
    partialU D (partialU D (fun t => r t*(a t)^2/P t)) z =
      partialU D Q z*(a z)^2/P z+4*Q z*a z*b z/P z+
      2*r z*((b z)^2+a z*partialU D b z)/P z-
      2*(Q z*(a z)^2+2*r z*a z*b z)*k z/(P z)^2-
      r z*(a z)^2*partialU D k z/(P z)^2+
      2*r z*(a z)^2*(k z)^2/(P z)^3 := by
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
  have hfirst : EqOn (partialU D (fun t => r t*(a t)^2/P t))
      (fun t => (Q t*(a t)^2+2*r t*a t*b t)/P t-r t*(a t)^2*k t/(P t)^2) D := by
    intro t ht
    exact gammaCoefficient_partialU (hD t ht)
      ((hr.differentiableOn (by norm_num)) t ht)
      ((ha2.differentiableOn (by norm_num)) t ht)
      ((hP2.differentiableOn (by norm_num)) t ht) (hP t ht)
  have dn1 : DifferentiableWithinAt ℝ (fun t => Q t*(a t)^2+2*r t*a t*b t) D z :=
    (dQ.mul (da.pow 2)).add (((dr.const_mul 2).mul da).mul db)
  have dn2 : DifferentiableWithinAt ℝ (fun t => r t*(a t)^2*k t) D z :=
    (dr.mul (da.pow 2)).mul dk
  have hn1 := partialU_eq_of_hasFDerivWithinAt
    (((dQ.hasFDerivWithinAt.mul (da.hasFDerivWithinAt.pow 2)).add
      (((dr.hasFDerivWithinAt.const_mul 2).mul da.hasFDerivWithinAt).mul db.hasFDerivWithinAt)))
    (hD z hz)
  have hn2 := partialU_eq_of_hasFDerivWithinAt
    ((dr.hasFDerivWithinAt.mul (da.hasFDerivWithinAt.pow 2)).mul dk.hasFDerivWithinAt)
    (hD z hz)
  simp only [add_apply,smul_apply,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,Pi.mul_apply,pow_one,
    Nat.reduceSub] at hn1 hn2
  change partialU D (fun t => Q t*(a t)^2+2*r t*a t*b t) z = _ at hn1
  change partialU D (fun t => r t*(a t)^2*k t) z = _ at hn2
  rw [partialU_congr hfirst hz,
    partialU_sub (f := fun t => (Q t*(a t)^2+2*r t*a t*b t)/P t)
      (g := fun t => r t*(a t)^2*k t/(P t)^2) (hD z hz)
      (Cont180.dwa_div dn1 dP hPn) (Cont180.dwa_div dn2 (dP.pow 2) (pow_ne_zero 2 hPn)),
    Cont180.partialU_div' (hD z hz) hPn dn1 dP,
    Cont180.partialU_div' (g := fun t => (P t)^2)
      (hD z hz) (pow_ne_zero 2 hPn) dn2 (dP.pow 2),
    hn1,hn2,partialU_sq (hD z hz) dP]
  simp only [P,Q,a,b,k,partialU] at hPn ⊢
  field_simp
  ring

end CriticalCollapse.RiEps
