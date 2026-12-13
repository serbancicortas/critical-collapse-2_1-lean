module

public import CriticalCollapse.Proofs.RiEps.Gamma
public import CriticalCollapse.Proofs.Rrx294.GammaJetAlgebra

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull

/-- Graph node RR-63-DC2-E2 (RR-63D-C2 §4.4): the exact second
outgoing gamma-difference expansion follows from C2 gamma fields on the
actual domain. It retains the square of the first log-difference jet. -/
theorem rr63Dc2E2_secondGammaIdentity
    {D : Set (ℝ × ℝ)} {g ge : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hG : ContDiffOn ℝ 2 g D)
    (hGE : ContDiffOn ℝ 2 ge D)
    (hg : ∀ q ∈ D, 0 < g q) (he : ∀ q ∈ D, 0 < ge q)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    let Xi := fun q => Real.log (ge q)-Real.log (g q)
    partialV D (partialV D (fun q => ge q-g q)) p =
      partialV D (partialV D g) p*(Real.exp (Xi p)-1)+
      2*partialV D g p*Real.exp (Xi p)*partialV D Xi p+
      g p*Real.exp (Xi p)*(partialV D (partialV D Xi) p+(partialV D Xi p)^2) := by
  intro Xi
  have hXi : ContDiffOn ℝ 2 Xi D :=
    (hGE.log (fun q hq => (he q hq).ne')).sub (hG.log (fun q hq => (hg q hq).ne'))
  have dg := hG.differentiableOn (by norm_num) p hp
  have dgv := differentiableWithinAt_partialV hG hD hp
  have dx := hXi.differentiableOn (by norm_num) p hp
  have dxv := differentiableWithinAt_partialV hXi hD hp
  have heq : EqOn (partialV D (fun q => ge q-g q))
      (fun q => partialV D g q*(Real.exp (Xi q)-1)+g q*Real.exp (Xi q)*partialV D Xi q) D := by
    intro q hq
    exact RiEps.gamma_log_conversion_partialV (hD q hq)
      (hG.differentiableOn (by norm_num) q hq) (hGE.differentiableOn (by norm_num) q hq)
      (hg q hq) (he q hq)
  have hd := (dgv.hasFDerivWithinAt.mul (dx.hasFDerivWithinAt.exp.sub_const 1)).add
    ((dg.hasFDerivWithinAt.mul dx.hasFDerivWithinAt.exp).mul dxv.hasFDerivWithinAt)
  have H := partialV_eq_of_hasFDerivWithinAt hd (hD p hp)
  change partialV D (fun q => partialV D g q*(Real.exp (Xi q)-1)+
    g q*Real.exp (Xi q)*partialV D Xi q) p = _ at H
  rw [partialV_congr heq hp,H]
  simp only [add_apply,smul_apply,smul_eq_mul]
  change (partialV D g p*(Real.exp (Xi p)*partialV D Xi p)+
    (Real.exp (Xi p)-1)*partialV D (partialV D g) p)+
    (g p*Real.exp (Xi p)*partialV D (partialV D Xi) p+
      partialV D Xi p*(g p*(Real.exp (Xi p)*partialV D Xi p)+
        Real.exp (Xi p)*partialV D g p)) = _
  ring

/-- Graph node RR-63-DC2-E2 (RR-63D-C2 §4.4): the five source terms
of the second log-difference derivative are exactly the product rule.
Q denotes r_e/p_e-r/p, T denotes r/p, A denotes delta-phi-v, and
P,S denote phi_e-v,phi-s-v. This analytic identity assumes no estimates. -/
theorem rr63Dc2E2_fiveTerms {D : Set (ℝ × ℝ)} {Q T A P S : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hD : UniqueDiffWithinAt ℝ D p)
    (hQ : DifferentiableWithinAt ℝ Q D p) (hT : DifferentiableWithinAt ℝ T D p)
    (hA : DifferentiableWithinAt ℝ A D p) (hP : DifferentiableWithinAt ℝ P D p)
    (hS : DifferentiableWithinAt ℝ S D p) :
    partialV D (fun q => Q q*(P q)^2+T q*A q*(P q+S q)) p =
      partialV D Q p*(P p)^2+2*Q p*P p*partialV D P p+
      partialV D T p*A p*(P p+S p)+T p*partialV D A p*(P p+S p)+
      T p*A p*(partialV D P p+partialV D S p) := by
  rw [partialV_add (f := fun q => Q q*(P q)^2)
      (g := fun q => T q*A q*(P q+S q)) hD (hQ.mul (hP.pow 2)) ((hT.mul hA).mul (hP.add hS)),
    partialV_mul (f := Q) (g := fun q => (P q)^2) hD hQ (hP.pow 2),partialV_sq hD hP,
    partialV_mul (f := fun q => T q*A q) (g := fun q => P q+S q)
      hD (hT.mul hA) (hP.add hS),partialV_mul hD hT hA,
    partialV_add hD hP hS]
  ring

end CriticalCollapse.RrChainB
