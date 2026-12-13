module

public import CriticalCollapse.Proofs.RiiEps.NullScalarPolynomials

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

/-- Graph node RIIE2-M: differentiating an identity for an
iterated derivative uses its original domain, including closed endpoints. -/
theorem iterated_within_of_row {J : Set ℝ} {F P Q : ℝ → ℝ} {j : ℕ}
    (hJ : UniqueDiffOn ℝ J)
    (hrow : EqOn (iteratedDerivWithin j F J) P J)
    (hP : ∀ x ∈ J, HasDerivWithinAt P (Q x) J x) :
    EqOn (iteratedDerivWithin (j+1) F J) Q J := by
  intro x hx
  rw [iteratedDerivWithin_succ, derivWithin_congr hrow (hrow hx)]
  exact (hP x hx).derivWithin (hJ x hx)

/-- Graph node RIIE2-M (source L.765, L.896–898; review C4): exact
within-domain radial polynomials for gamma, gammabar and N=nphi.
Only the first-order Bondi identities and C3 scalar regularity are used. -/
theorem bondi_within_polynomials {J : Set ℝ} {f g b N : ℝ → ℝ} {L : ℝ}
    (hJ : UniqueDiffOn ℝ J) (hf : ContDiffOn ℝ 3 f J)
    (hx0 : ∀ x ∈ J, x ≠ 0)
    (hg : ∀ x ∈ J, HasDerivWithinAt g (g x*x*(derivWithin f J x)^2) J x)
    (hb : ∀ x ∈ J, HasDerivWithinAt b (-L*g x*x) J x)
    (hN : ∀ x ∈ J, HasDerivWithinAt N
      (b x*derivWithin f J x/(4*x)-N x/(2*x)) J x) :
    ∀ x ∈ J,
      let p := derivWithin f J x
      let q := iteratedDerivWithin 2 f J x
      let z := iteratedDerivWithin 3 f J x
      iteratedDerivWithin 1 g J x = g x*x*p^2 ∧
      iteratedDerivWithin 2 g J x = g x*(x^2*p^4+p^2+2*x*p*q) ∧
      iteratedDerivWithin 3 g J x = g x*(x^3*p^6+3*x*p^4+6*x^2*p^3*q+
        4*p*q+2*x*q^2+2*x*p*z) ∧
      iteratedDerivWithin 1 b J x = -L*g x*x ∧
      iteratedDerivWithin 2 b J x = -L*(g x+x*(g x*x*p^2)) ∧
      iteratedDerivWithin 3 b J x = -L*(2*(g x*x*p^2)+x*(g x*(x^2*p^4+p^2+2*x*p*q))) ∧
      iteratedDerivWithin 1 N J x = b x*p/(4*x)-N x/(2*x) ∧
      iteratedDerivWithin 2 N J x = b x*q/(4*x)+(-L*g x/4-3*b x/(8*x^2))*p+
        3*N x/(4*x^2) ∧
      iteratedDerivWithin 3 N J x = b x*z/(4*x)+(-L*g x/2-5*b x/(8*x^2))*q+
        (-L*(g x*x*p^2)/4+3*L*g x/(8*x)+15*b x/(16*x^3))*p-
        15*N x/(8*x^3) := by
  let p := derivWithin f J
  let q := iteratedDerivWithin 2 f J
  let z := iteratedDerivWithin 3 f J
  have hp : ∀ x ∈ J, HasDerivWithinAt p (q x) J x := by
    intro x hx
    have hh := (hf.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) hJ x hx).hasDerivWithinAt
    simpa only [p,q,show 2=1+1 from rfl,iteratedDerivWithin_succ,iteratedDerivWithin_one,iteratedDerivWithin_zero] using hh
  have hq : ∀ x ∈ J, HasDerivWithinAt q (z x) J x := by
    intro x hx
    have hh := (hf.differentiableOn_iteratedDerivWithin (m := 2) (by norm_num) hJ x hx).hasDerivWithinAt
    simpa only [q,z,show 3=2+1 from rfl,iteratedDerivWithin_succ] using hh
  have h1g : EqOn (iteratedDerivWithin 1 g J) (fun x => g x*x*(p x)^2) J := by
    intro x hx
    simpa only [iteratedDerivWithin_one,p] using (hg x hx).derivWithin (hJ x hx)
  have hdg1 : ∀ x ∈ J, HasDerivWithinAt (fun x => g x*x*(p x)^2)
      (g x*(x^2*(p x)^4+(p x)^2+2*x*p x*q x)) J x := by
    intro x hx
    exact gamma_second_polynomial (hg x hx) (hasDerivWithinAt_id x J) (hp x hx)
  have h2g := iterated_within_of_row hJ h1g hdg1
  have hdg2 : ∀ x ∈ J, HasDerivWithinAt
      (fun x => g x*(x^2*(p x)^4+(p x)^2+2*x*p x*q x))
      (g x*(x^3*(p x)^6+3*x*(p x)^4+6*x^2*(p x)^3*q x+
        4*p x*q x+2*x*(q x)^2+2*x*p x*z x)) J x := by
    intro x hx
    exact gamma_third_polynomial (hg x hx) (hasDerivWithinAt_id x J) (hp x hx) (hq x hx)
  have h3g := iterated_within_of_row hJ h2g hdg2
  have h1b : EqOn (iteratedDerivWithin 1 b J) (fun x => -L*g x*x) J := by
    intro x hx
    simpa only [iteratedDerivWithin_one] using (hb x hx).derivWithin (hJ x hx)
  have hdb1 : ∀ x ∈ J, HasDerivWithinAt (fun x => -L*g x*x)
      (-L*(g x+x*(g x*x*(p x)^2))) J x := by
    intro x hx
    exact gammabar_second_polynomial (hg x hx) (hasDerivWithinAt_id x J)
  have h2b := iterated_within_of_row hJ h1b hdb1
  have hdb2 : ∀ x ∈ J, HasDerivWithinAt (fun x => -L*(g x+x*(g x*x*(p x)^2)))
      (-L*(2*(g x*x*(p x)^2)+x*(g x*(x^2*(p x)^4+(p x)^2+2*x*p x*q x)))) J x := by
    intro x hx
    exact gammabar_third_polynomial (hg x hx) (hdg1 x hx) (hasDerivWithinAt_id x J)
  have h3b := iterated_within_of_row hJ h2b hdb2
  have h1N : EqOn (iteratedDerivWithin 1 N J) (fun x => b x*p x/(4*x)-N x/(2*x)) J := by
    intro x hx
    simpa only [iteratedDerivWithin_one,p] using (hN x hx).derivWithin (hJ x hx)
  have hdN1 : ∀ x ∈ J, HasDerivWithinAt (fun x => b x*p x/(4*x)-N x/(2*x))
      (b x*q x/(4*x)+(-L*g x/4-3*b x/(8*x^2))*p x+3*N x/(4*x^2)) J x := by
    intro x hx
    exact nphi_second_expanded (hx0 x hx) (hb x hx) (hp x hx) (hN x hx)
  have h2N := iterated_within_of_row hJ h1N hdN1
  have hdN2 : ∀ x ∈ J, HasDerivWithinAt
      (fun x => b x*q x/(4*x)+(-L*g x/4-3*b x/(8*x^2))*p x+3*N x/(4*x^2))
      (b x*z x/(4*x)+(-L*g x/2-5*b x/(8*x^2))*q x+
        (-L*(g x*x*(p x)^2)/4+3*L*g x/(8*x)+15*b x/(16*x^3))*p x-
        15*N x/(8*x^3)) J x := by
    intro x hx
    exact nphi_third_expanded (hx0 x hx) (hg x hx) (hb x hx) (hp x hx) (hq x hx) (hN x hx)
  have h3N := iterated_within_of_row hJ h2N hdN2
  intro x hx
  exact ⟨h1g hx,h2g hx,h3g hx,h1b hx,h2b hx,h3b hx,h1N hx,h2N hx,h3N hx⟩

end CriticalCollapse.RiiEps
