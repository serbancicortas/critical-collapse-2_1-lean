module

public import CriticalCollapse.Proofs.Rij276.SqrtCalculus

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull Cont180 Rij276

/-- Graph node RIB-C3PHI, P-G2 auxiliary H (RI-GAPS-B L262–264):
the actual first outgoing derivative of H=r^(-3/2) r_u r_v at
positive radius, with every derivative within the original domain. -/
theorem ribC3phi_H_first5 {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hcl : p ∈ closure (interior D)) (hrp : 0 < r p) :
    let S := Real.sqrt (r p)
    partialV D (fun q => partialU D r q*partialV D r q/(Real.sqrt (r q))^3) p =
      (partialU D (partialV D r) p*partialV D r p+
        partialU D r p*partialV D (partialV D r) p)/S^3-
      3*partialU D r p*(partialV D r p)^2/(2*S^5) := by
  intro Sp
  let S := fun q => Real.sqrt (r q)
  have dr := hr.differentiableOn (by norm_num) p hp
  have dru := differentiableWithinAt_partialU hr hD hp
  have drv := differentiableWithinAt_partialV hr hD hp
  have dS : DifferentiableWithinAt ℝ S D p := dr.sqrt hrp.ne'
  have hS : S p ≠ 0 := (Real.sqrt_pos.mpr hrp).ne'
  have ep3 : partialV D (fun q => (S q)^3) p = 3*(S p)^2*partialV D S p := by
    rw [partialV_comp_real (hD p hp) (hasDerivAt_pow 3 (S p)) dS]
    norm_num
  have hh := partialV_div' (hD p hp) (pow_ne_zero 3 hS) (dru.mul drv) (dS.pow 3)
  have hepow : S^3 = (fun q => (S q)^3) := by funext q; exact Pi.pow_apply S 3 q
  have hemul : (partialU D r)*(partialV D r) = (fun q => partialU D r q*partialV D r q) := rfl
  rw [hepow,hemul] at hh
  change partialV D (fun q => partialU D r q*partialV D r q/(S q)^3) p = _ at hh
  rw [hh,partialV_mul (hD p hp) dru drv,ep3,partialV_sqrt (hD p hp) dr hrp.ne',
    ← partialU_partialV_comm hr hD hp hcl]
  dsimp only [S,Sp]
  field_simp

end CriticalCollapse.Ria279
