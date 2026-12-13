module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

/-- Graph nodes RIIE1-BD and RIIE2-M ( C4):
differentiating gamma_r=gamma*r*phi_r² gives the exact second radial polynomial. -/
theorem gamma_second_polynomial {S : Set ℝ} {x : ℝ} {γ r p : ℝ → ℝ} {q : ℝ}
    (hγ : HasDerivWithinAt γ (γ x * r x * p x^2) S x)
    (hr : HasDerivWithinAt r 1 S x) (hp : HasDerivWithinAt p q S x) :
    HasDerivWithinAt (fun t => γ t * r t * p t^2)
      (γ x * ((r x)^2 * (p x)^4 + (p x)^2 + 2*r x*p x*q)) S x := by
  convert (hγ.mul hr).mul (hp.pow 2) using 1
  simp only [Pi.mul_apply, Pi.pow_apply]
  ring

/-- Graph node RIIE2-M ( C4):
the third radial polynomial has exactly one gamma factor. -/
theorem gamma_third_polynomial {S : Set ℝ} {x : ℝ} {γ r p q : ℝ → ℝ} {z : ℝ}
    (hγ : HasDerivWithinAt γ (γ x * r x * p x^2) S x)
    (hr : HasDerivWithinAt r 1 S x) (hp : HasDerivWithinAt p (q x) S x)
    (hq : HasDerivWithinAt q z S x) :
    HasDerivWithinAt (fun t => γ t * ((r t)^2 * (p t)^4 + (p t)^2 + 2*r t*p t*q t))
      (γ x * ((r x)^3*(p x)^6 + 3*r x*(p x)^4 + 6*(r x)^2*(p x)^3*q x +
        4*p x*q x + 2*r x*(q x)^2 + 2*r x*p x*z)) S x := by
  convert hγ.mul ((((hr.pow 2).mul (hp.pow 4)).add (hp.pow 2)).add
    (((hr.mul hp).mul hq).const_mul 2)) using 1
  · ext t
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply]
    ring
  · simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply]
    ring

/-- Graph node RIIE2-M ( C4):
the gammabar second derivative uses only gamma and its first derivative. -/
theorem gammabar_second_polynomial {S : Set ℝ} {x Λ : ℝ} {γ r : ℝ → ℝ} {γ1 : ℝ}
    (hγ : HasDerivWithinAt γ γ1 S x) (hr : HasDerivWithinAt r 1 S x) :
    HasDerivWithinAt (fun t => -Λ * γ t * r t) (-Λ * (γ x + r x * γ1)) S x := by
  convert (hγ.mul hr).const_mul (-Λ) using 1
  · ext t
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Graph node RIIE2-M ( C4):
the gammabar third derivative uses gamma radial order at most two. -/
theorem gammabar_third_polynomial {S : Set ℝ} {x Λ : ℝ} {γ γ1 r : ℝ → ℝ} {γ2 : ℝ}
    (hγ : HasDerivWithinAt γ (γ1 x) S x)
    (hγ1 : HasDerivWithinAt γ1 γ2 S x) (hr : HasDerivWithinAt r 1 S x) :
    HasDerivWithinAt (fun t => -Λ * (γ t + r t * γ1 t))
      (-Λ * (2*γ1 x + r x*γ2)) S x := by
  convert (hγ.add (hr.mul hγ1)).const_mul (-Λ) using 1
  ring

/-- Graph nodes RIIE1-BD and RIIE2-M (source L.765; review C4):
the second derivative of N=nphi follows from N_r=A*phi_r+B*N. -/
theorem nphi_second_polynomial {S : Set ℝ} {x : ℝ} {A B p N : ℝ → ℝ}
    {A1 B1 q : ℝ} (hA : HasDerivWithinAt A A1 S x)
    (hB : HasDerivWithinAt B B1 S x) (hp : HasDerivWithinAt p q S x)
    (hN : HasDerivWithinAt N (A x*p x+B x*N x) S x) :
    HasDerivWithinAt (fun t => A t*p t+B t*N t)
      (A x*q+(A1+B x*A x)*p x+(B1+(B x)^2)*N x) S x := by
  convert (hA.mul hp).add (hB.mul hN) using 1
  ring

/-- Graph node RIIE2-M ( C4):
the third derivative of N uses scalar radial order at most three and A,B order at most two. -/
theorem nphi_third_polynomial {S : Set ℝ} {x : ℝ} {A A1 B B1 p q N : ℝ → ℝ}
    {A2 B2 z : ℝ} (hA : HasDerivWithinAt A (A1 x) S x)
    (hA1 : HasDerivWithinAt A1 A2 S x) (hB : HasDerivWithinAt B (B1 x) S x)
    (hB1 : HasDerivWithinAt B1 B2 S x) (hp : HasDerivWithinAt p (q x) S x)
    (hq : HasDerivWithinAt q z S x)
    (hN : HasDerivWithinAt N (A x*p x+B x*N x) S x) :
    HasDerivWithinAt (fun t => A t*q t+(A1 t+B t*A t)*p t+(B1 t+(B t)^2)*N t)
      (A x*z+(2*A1 x+B x*A x)*q x+
        (A2+2*B1 x*A x+B x*A1 x+(B x)^2*A x)*p x+
        (B2+3*B x*B1 x+(B x)^3)*N x) S x := by
  convert ((hA.mul hq).add ((hA1.add (hB.mul hA)).mul hp)).add
    ((hB1.add (hB.pow 2)).mul hN) using 1
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply]
  ring

end CriticalCollapse.RiiEps
