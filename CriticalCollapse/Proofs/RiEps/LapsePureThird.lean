module

public import CriticalCollapse.Proofs.RiEps.FiniteMixedRectangle
public import CriticalCollapse.Proofs.RiEps.PowerTransport

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-HU ( §2, U8): the actual
log-lapse mixed equation is C2 under primitive C3 solution regularity.
No pure fourth lapse derivative is required. -/
theorem lapseMixed_contDiffOn
    {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {Lambda : ℝ}
    (hs : IsDoubleNullSolution 3 Lambda D O r phi) :
    ContDiffOn ℝ 2 (partialU D (partialV D (fun q => Real.log (O q)))) D := by
  have hfU : ContDiffOn ℝ 2 (partialU D phi) D := contDiffOn_partialU hs.2.2.2.2.1 hs.2.1
  have hfV : ContDiffOn ℝ 2 (partialV D phi) D := contDiffOn_partialV hs.2.2.2.2.1 hs.2.1
  have H : ContDiffOn ℝ 2 (fun q => -partialU D phi q*partialV D phi q+(Lambda/2)*O q) D :=
    (hfU.neg.mul hfV).add (contDiffOn_const.mul (hs.2.2.1.of_le (by norm_num)))
  apply H.congr
  intro q hq
  have he := (hs.2.2.2.2.2.2 q hq).2.2.1
  linarith only [he]

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.8, U8): the differentiated
lapse source has all four terms with their correct coefficients. This
identity differentiates only products of C2 scalar first jets. -/
theorem lapse_thirdU_equation
    {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {Lambda : ℝ}
    (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (partialU D (partialU D (partialV D (fun q => Real.log (O q))))) p =
      -partialU D (partialU D (partialU D phi)) p*partialV D phi p-
      2*partialU D (partialU D phi) p*partialU D (partialV D phi) p-
      partialU D phi p*partialU D (partialU D (partialV D phi)) p+
      (Lambda/2)*partialU D (partialU D O) p := by
  have hfU : ContDiffOn ℝ 2 (partialU D phi) D := contDiffOn_partialU hs.2.2.2.2.1 hs.2.1
  have hfV : ContDiffOn ℝ 2 (partialV D phi) D := contDiffOn_partialV hs.2.2.2.2.1 hs.2.1
  have heq : EqOn (partialU D (partialV D (fun q => Real.log (O q))))
      (fun q => -partialU D phi q*partialV D phi q+(Lambda/2)*O q) D := by
    intro q hq
    have he := (hs.2.2.2.2.2.2 q hq).2.2.1
    linarith only [he]
  have heq2 : EqOn (partialU D (partialU D (partialV D (fun q => Real.log (O q)))))
      (fun q => -partialU D (partialU D phi) q*partialV D phi q-
        partialU D phi q*partialU D (partialV D phi) q+(Lambda/2)*partialU D O q) D := by
    intro q hq
    have H := partialU_eq_of_hasFDerivWithinAt
      ((((hfU.differentiableOn (by norm_num)) q hq).hasFDerivWithinAt.neg.mul
        ((hfV.differentiableOn (by norm_num)) q hq).hasFDerivWithinAt).add
        (((hs.2.2.1.differentiableOn (by norm_num)) q hq).hasFDerivWithinAt.const_mul (Lambda/2))) (hs.2.1 q hq)
    change partialU D (fun q => -partialU D phi q*partialV D phi q+(Lambda/2)*O q) q = _ at H
    rw [partialU_congr heq hq,H]
    simp only [add_apply,smul_apply,smul_eq_mul]
    change (-partialU D phi q*partialU D (partialV D phi) q+
      partialV D phi q*(-partialU D (partialU D phi) q))+(Lambda/2)*partialU D O q = _
    ring
  have dfu := (hfU.differentiableOn (by norm_num)) p hp
  have dfv := (hfV.differentiableOn (by norm_num)) p hp
  have dfuu := differentiableWithinAt_partialU hfU hs.2.1 hp
  have dfuv := differentiableWithinAt_partialU hfV hs.2.1 hp
  have dOu := differentiableWithinAt_partialU (hs.2.2.1.of_le (by norm_num)) hs.2.1 hp
  have H := partialU_eq_of_hasFDerivWithinAt
    (((dfuu.hasFDerivWithinAt.neg.mul dfv.hasFDerivWithinAt).sub
      (dfu.hasFDerivWithinAt.mul dfuv.hasFDerivWithinAt)).add
        (dOu.hasFDerivWithinAt.const_mul (Lambda/2))) (hs.2.1 p hp)
  change partialU D (fun q => -partialU D (partialU D phi) q*partialV D phi q-
      partialU D phi q*partialU D (partialV D phi) q+(Lambda/2)*partialU D O q) p = _ at H
  rw [partialU_congr heq2 hp,H]
  simp only [add_apply,sub_apply,smul_apply,smul_eq_mul]
  change ((-partialU D (partialU D phi) p*partialU D (partialV D phi) p+
    partialV D phi p*(-partialU D (partialU D (partialU D phi)) p))-
    (partialU D phi p*partialU D (partialU D (partialV D phi)) p+
      partialU D (partialV D phi) p*partialU D (partialU D phi) p))+
    (Lambda/2)*partialU D (partialU D O) p = _
  ring

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.8, U8): the actual
third-u lapse jet has an outgoing derivative on a closed rectangle.
The finite mixed derivative gain is derived from the primitive equation. -/
theorem lapse_thirdU_rectangle
    {D : Set (ℝ × ℝ)} {I J : Set ℝ}
    {O r phi : ℝ × ℝ → ℝ} {Lambda : ℝ}
    (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    (hclosure : D ⊆ closure (interior D))
    (hI : I.OrdConnected) (hJ : J.OrdConnected) (hIn : I.Nontrivial)
    (hsub : I ×ˢ J ⊆ D) {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    HasDerivWithinAt
      (fun t => partialU D (partialU D (partialU D (fun q => Real.log (O q)))) (p.1,t))
      (-partialU D (partialU D (partialU D phi)) p*partialV D phi p-
      2*partialU D (partialU D phi) p*partialU D (partialV D phi) p-
      partialU D phi p*partialU D (partialU D (partialV D phi)) p+
      (Lambda/2)*partialU D (partialU D O) p) J p.2 := by
  have hL : ContDiffOn ℝ 3 (fun q => Real.log (O q)) D :=
    hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have H := thirdU_rectangle_of_mixed_regular hs.2.1 hclosure hI hJ hIn hsub hL
    (fun q hq => lapseMixed_contDiffOn hs q (hsub hq)) hp
  rw [lapse_thirdU_equation hs (hsub hp)] at H
  exact H

end CriticalCollapse.RiEps
