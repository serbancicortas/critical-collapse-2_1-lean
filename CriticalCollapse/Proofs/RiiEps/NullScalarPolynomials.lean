module

public import CriticalCollapse.Proofs.RiiEps.BondiAlgebra

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

/-- Graph node RIIE2-M (source L.765; review C4): the fully expanded
second radial null-scalar derivative, with the factor two in the wave equation. -/
theorem nphi_second_expanded {J : Set ℝ} {x L : ℝ} {g b p N : ℝ → ℝ} {q : ℝ}
    (hx : x ≠ 0)
    (hb : HasDerivWithinAt b (-L*g x*x) J x)
    (hp : HasDerivWithinAt p q J x)
    (hN : HasDerivWithinAt N (b x*p x/(4*x)-N x/(2*x)) J x) :
    HasDerivWithinAt (fun t => b t*p t/(4*t)-N t/(2*t))
      (b x*q/(4*x)+(-L*g x/4-3*b x/(8*x^2))*p x+3*N x/(4*x^2)) J x := by
  have hi := hasDerivWithinAt_id x J
  convert ((hb.mul hp).div (hi.const_mul 4) (by exact mul_ne_zero (by norm_num) hx)).sub
    (hN.div (hi.const_mul 2) (by exact mul_ne_zero (by norm_num) hx)) using 1
  · ext t
    simp only [id_eq, Pi.mul_apply, Pi.sub_apply, Pi.div_apply]
  · simp only [id_eq, Pi.mul_apply]
    field_simp [hx]
    ring

/-- Graph node RIIE2-M (source L.765; review C4): the expanded third
radial null-scalar derivative uses only scalar derivatives through order three. -/
theorem nphi_third_expanded {J : Set ℝ} {x L : ℝ} {g b p q N : ℝ → ℝ} {z : ℝ}
    (hx : x ≠ 0)
    (hg : HasDerivWithinAt g (g x*x*(p x)^2) J x)
    (hb : HasDerivWithinAt b (-L*g x*x) J x)
    (hp : HasDerivWithinAt p (q x) J x) (hq : HasDerivWithinAt q z J x)
    (hN : HasDerivWithinAt N (b x*p x/(4*x)-N x/(2*x)) J x) :
    HasDerivWithinAt (fun t => b t*q t/(4*t)+(-L*g t/4-3*b t/(8*t^2))*p t+
      3*N t/(4*t^2))
      (b x*z/(4*x)+(-L*g x/2-5*b x/(8*x^2))*q x+
        (-L*(g x*x*(p x)^2)/4+3*L*g x/(8*x)+15*b x/(16*x^3))*p x-
        15*N x/(8*x^3)) J x := by
  have hi := hasDerivWithinAt_id x J
  have h4 : 4*x ≠ 0 := mul_ne_zero (by norm_num) hx
  have h8 : 8*x^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hx)
  have h42 : 4*x^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hx)
  have hd0 := (hb.mul hq).div (hi.const_mul 4) h4
  have hd1 := ((hg.const_mul (-L)).div_const 4).sub
    ((hb.const_mul 3).div ((hi.pow 2).const_mul 8) h8)
  have hd2 := (hN.const_mul 3).div ((hi.pow 2).const_mul 4) h42
  convert (hd0.add (hd1.mul hp)).add hd2 using 1
  · ext t
    simp only [id_eq, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.div_apply, Pi.pow_apply]
  · simp only [id_eq, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.div_apply, Pi.pow_apply]
    field_simp [hx]
    ring

end CriticalCollapse.RiiEps
