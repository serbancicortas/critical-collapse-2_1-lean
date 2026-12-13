module

public import CriticalCollapse.Proofs.RiEps.ScalarCommutation

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-HU (RIEOPEN-CLOSE T2v): the complete v derivative
of G2 follows from C3 radius/scalar fields. All mixed-partial swaps are
proved on the closed within-domain carrier. -/
theorem scalarWave_secondU_source_partialV
    {D : Set (ℝ × ℝ)} {r phi : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hclosure : D ⊆ closure (interior D))
    (hr : ContDiffOn ℝ 3 r D) (hf : ContDiffOn ℝ 3 phi D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (fun q => -3*partialU D r q*partialU D (partialV D phi) q-
      partialU D (partialU D r) q*partialV D phi q-
      partialU D (partialV D r) q*partialU D phi q) p =
      -4*partialU D (partialV D r) p*partialU D (partialV D phi) p-
      3*partialU D r p*partialU D (partialV D (partialV D phi)) p-
      partialU D (partialU D (partialV D r)) p*partialV D phi p-
      partialU D (partialU D r) p*partialV D (partialV D phi) p-
      partialU D (partialV D (partialV D r)) p*partialU D phi p := by
  have hrU : ContDiffOn ℝ 2 (partialU D r) D := contDiffOn_partialU hr hD
  have hrV : ContDiffOn ℝ 2 (partialV D r) D := contDiffOn_partialV hr hD
  have hfV : ContDiffOn ℝ 2 (partialV D phi) D := contDiffOn_partialV hf hD
  have hr2 : ContDiffOn ℝ 2 r D := hr.of_le (by norm_num)
  have hf2 : ContDiffOn ℝ 2 phi D := hf.of_le (by norm_num)
  have dru := (hrU.differentiableOn (by norm_num)) p hp
  have druu := differentiableWithinAt_partialU hrU hD hp
  have druv := differentiableWithinAt_partialU hrV hD hp
  have dfu := differentiableWithinAt_partialU hf2 hD hp
  have dfv := differentiableWithinAt_partialV hf2 hD hp
  have dfuv := differentiableWithinAt_partialU hfV hD hp
  have hd := ((((dru.hasFDerivWithinAt.const_mul (-3)).mul dfuv.hasFDerivWithinAt).sub
    (druu.hasFDerivWithinAt.mul dfv.hasFDerivWithinAt)).sub
      (druv.hasFDerivWithinAt.mul dfu.hasFDerivWithinAt))
  have he := partialV_eq_of_hasFDerivWithinAt hd (hD p hp)
  change partialV D (fun q => -3*partialU D r q*partialU D (partialV D phi) q-
      partialU D (partialU D r) q*partialV D phi q-
      partialU D (partialV D r) q*partialU D phi q) p = _ at he
  rw [he]
  simp only [sub_apply,smul_apply,smul_eq_mul]
  change ((-3*partialU D r p*partialV D (partialU D (partialV D phi)) p+
    partialU D (partialV D phi) p*(-3*partialV D (partialU D r) p))-
    (partialU D (partialU D r) p*partialV D (partialV D phi) p+
      partialV D phi p*partialV D (partialU D (partialU D r)) p))-
    (partialU D (partialV D r) p*partialV D (partialU D phi) p+
      partialU D phi p*partialV D (partialU D (partialV D r)) p) = _
  have hswapR : EqOn (partialU D (partialV D r)) (partialV D (partialU D r)) D :=
    fun q hq => partialU_partialV_comm hr2 hD hq (hclosure hq)
  have hthirdR : partialV D (partialU D (partialU D r)) p =
      partialU D (partialU D (partialV D r)) p := by
    rw [partialU_congr hswapR hp]
    exact (partialU_partialV_comm hrU hD hp (hclosure hp)).symm
  rw [← partialU_partialV_comm hr2 hD hp (hclosure hp),
    ← partialU_partialV_comm hf2 hD hp (hclosure hp),hthirdR,
    ← partialU_partialV_comm hrV hD hp (hclosure hp),
    ← partialU_partialV_comm hfV hD hp (hclosure hp)]
  ring

end CriticalCollapse.RiEps
