module

public import CriticalCollapse.Proofs.Ria279.F2CoefficientIdentityFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Filter Topology DoubleNull GarfExact Cont180 Rij276

/-- Graph node RIB-F2, exact six-term expansion (2.4.1)
(RI-GAPS-B L220–225): differentiating the actual forcing twice away
from Gamma requires only C3 radius, already in the source contract. -/
theorem ribF2_forcing_second {D : Set (ℝ × ℝ)} {Λ c : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hD0 : D ⊆ D0) {p : ℝ × ℝ} (hp : p ∈ D) (hR : radius p ≠ 0) :
    let P := scalarP D r
    let Q := scalarQ D r
    let gU := partialU D0 (phi c)
    let gV := partialV D0 (phi c)
    partialV D (partialV D (scalarForcing D r c)) p =
      -partialV D (partialV D P) p*gV p-2*partialV D P p*partialV D gV p-
      P p*partialV D (partialV D gV) p+partialV D (partialV D Q) p*gU p+
      2*partialV D Q p*partialV D gU p+Q p*partialV D (partialV D gU) p := by
  intro P Q gU gV
  have reg := ribF2_coefficient_regular hs.2.1 hs.2.2.2.1 hp hR
  have dP := reg.1.differentiableWithinAt (by norm_num)
  have dQ := reg.2.differentiableWithinAt (by norm_num)
  have dPv : DifferentiableWithinAt ℝ (partialV D P) D p :=
    (reg.1.fderivWithin_right_apply (m := 1) contDiffWithinAt_const hs.2.1 (by norm_num) hp).differentiableWithinAt (by norm_num)
  have dQv : DifferentiableWithinAt ℝ (partialV D Q) D p :=
    (reg.2.fderivWithin_right_apply (m := 1) contDiffWithinAt_const hs.2.1 (by norm_num) hp).differentiableWithinAt (by norm_num)
  have hg3 : ContDiffOn ℝ 3 (phi c) D0 := (garfExact_smooth c).2.of_le (by norm_num)
  have hGD := (garfExact_solution c 2 le_rfl).2.1
  have hU2 : ContDiffOn ℝ 2 gU D := (contDiffOn_partialU (n := 2) hg3 hGD).mono hD0
  have hV2 : ContDiffOn ℝ 2 gV D := (contDiffOn_partialV (n := 2) hg3 hGD).mono hD0
  have dgu := hU2.differentiableOn (by norm_num) p hp
  have dgv := hV2.differentiableOn (by norm_num) p hp
  have dguv := differentiableWithinAt_partialV hU2 hs.2.1 hp
  have dgvv := differentiableWithinAt_partialV hV2 hs.2.1 hp
  have he : (partialV D (scalarForcing D r c)) =ᶠ[𝓝[D] p]
      (fun q => (partialV D Q q*gU q+Q q*partialV D gU q)-
        (partialV D P q*gV q+P q*partialV D gV q)) := by
    filter_upwards [self_mem_nhdsWithin,
      ((garfExact_radius_jet p).hasFDerivWithinAt (s := D)).continuousWithinAt.eventually_ne hR] with q hq hqR
    have hh := c2phiMain_forcingDerivative (c := c) hs hD0 hq hqR
    dsimp only at hh
    dsimp only [P,Q,gU,gV]
    linarith only [hh]
  have heV := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) (he.fderivWithin_eq_of_mem hp)
  change partialV D (partialV D (scalarForcing D r c)) p =
    partialV D (fun q => (partialV D Q q*gU q+Q q*partialV D gU q)-
      (partialV D P q*gV q+P q*partialV D gV q)) p at heV
  have es := partialV_sub (hs.2.1 p hp)
    ((dQv.mul dgu).add (dQ.mul dguv)) ((dPv.mul dgv).add (dP.mul dgvv))
  have ea := partialV_add (hs.2.1 p hp) (dQv.mul dgu) (dQ.mul dguv)
  have eb := partialV_add (hs.2.1 p hp) (dPv.mul dgv) (dP.mul dgvv)
  have e1 := partialV_mul (hs.2.1 p hp) dQv dgu
  have e2 := partialV_mul (hs.2.1 p hp) dQ dguv
  have e3 := partialV_mul (hs.2.1 p hp) dPv dgv
  have e4 := partialV_mul (hs.2.1 p hp) dP dgvv
  simp only [Pi.add_def,Pi.mul_def] at es ea eb e1 e2 e3 e4
  rw [heV,es,ea,eb,e1,e2,e3,e4]
  ring

end CriticalCollapse.Ria279
