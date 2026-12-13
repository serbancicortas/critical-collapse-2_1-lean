module

public import CriticalCollapse.Proofs.Ria279.C2Commute

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull

/-- Graph node RIB-C3PHI, twice commuted scalar wave equation
(RI-GAPS-B L254–275; arXiv v1 L.1261–1263): all seven terms of the
third-scalar transport equation, under qualitative C4 scalar regularity.
This is a calculus intermediate; its regularity premise is not a new
source hypothesis in any root theorem. -/
theorem ribC3phi_commutedWave {D : Set (ℝ × ℝ)} {r f F : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D)
    (hf : ContDiffOn ℝ 4 f D) (hF : ContDiffOn ℝ 2 F D)
    (hcl : ∀ q ∈ D, q ∈ closure (interior D))
    (he : EqOn (fun q => 2*r q*partialU D (partialV D f) q)
      (fun q => F q-partialU D r q*partialV D f q-partialV D r q*partialU D f q) D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    2*r p*partialU D (partialV D (partialV D (partialV D f))) p+
      partialU D r p*partialV D (partialV D (partialV D f)) p =
      partialV D (partialV D F) p-
        5*partialV D r p*partialU D (partialV D (partialV D f)) p-
        4*partialV D (partialV D r) p*partialU D (partialV D f) p-
        2*partialU D (partialV D r) p*partialV D (partialV D f) p-
        partialU D (partialV D (partialV D r)) p*partialV D f p-
        partialV D (partialV D (partialV D r)) p*partialU D f p := by
  have hf3 : ContDiffOn ℝ 3 f D := hf.of_le (by norm_num)
  have hr2 : ContDiffOn ℝ 2 r D := hr.of_le (by norm_num)
  have hf2 : ContDiffOn ℝ 2 f D := hf.of_le (by norm_num)
  have hfv3 := contDiffOn_partialV (n := 3) hf hD
  have hfv2 : ContDiffOn ℝ 2 (partialV D f) D := hfv3.of_le (by norm_num)
  have hfvv2 := contDiffOn_partialV (n := 2) hfv3 hD
  have hrv2 := contDiffOn_partialV (n := 2) hr hD
  have e1 : EqOn (fun q => 2*r q*partialU D (partialV D (partialV D f)) q)
      (fun q => partialV D F q-3*partialV D r q*partialU D (partialV D f) q-
        partialU D (partialV D r) q*partialV D f q-
        partialU D r q*partialV D (partialV D f) q-
        partialV D (partialV D r) q*partialU D f q) D := by
    intro q hq
    exact c2phiMain_commutedWave hD hr hf3 he hq (hcl q hq) (hF.differentiableOn (by norm_num) q hq)
  have dr := hr.differentiableOn (by norm_num) p hp
  have dru := differentiableWithinAt_partialU hr2 hD hp
  have drv := differentiableWithinAt_partialV hr2 hD hp
  have dfu := differentiableWithinAt_partialU hf2 hD hp
  have dfv := differentiableWithinAt_partialV hf2 hD hp
  have dfvv := differentiableWithinAt_partialV hfv2 hD hp
  have dfuv := differentiableWithinAt_partialU hfv2 hD hp
  have dfuvv := differentiableWithinAt_partialU hfvv2 hD hp
  have druv := differentiableWithinAt_partialU hrv2 hD hp
  have drvv := differentiableWithinAt_partialV hrv2 hD hp
  have dFv := differentiableWithinAt_partialV hF hD hp
  have ed := partialV_congr e1 hp
  have eL := partialV_mul (hD p hp) (dr.const_mul 2) dfuvv
  have eC := GT03.partialV_const_mul 2 (hD p hp) dr
  have eS1 := partialV_sub (hD p hp)
    (((dFv.sub ((drv.const_mul 3).mul dfuv)).sub (druv.mul dfv)).sub (dru.mul dfvv)) (drvv.mul dfu)
  have eS2 := partialV_sub (hD p hp)
    ((dFv.sub ((drv.const_mul 3).mul dfuv)).sub (druv.mul dfv)) (dru.mul dfvv)
  have eS3 := partialV_sub (hD p hp) (dFv.sub ((drv.const_mul 3).mul dfuv)) (druv.mul dfv)
  have eS4 := partialV_sub (hD p hp) dFv ((drv.const_mul 3).mul dfuv)
  have eM1 := partialV_mul (hD p hp) (drv.const_mul 3) dfuv
  have eM2 := partialV_mul (hD p hp) druv dfv
  have eM3 := partialV_mul (hD p hp) dru dfvv
  have eM4 := partialV_mul (hD p hp) drvv dfu
  have e3 := GT03.partialV_const_mul 3 (hD p hp) drv
  simp only [Pi.sub_def,Pi.mul_def] at eS1 eS2 eS3 eS4 eM1 eM2 eM3 eM4
  rw [eL,eC,eS1,eS2,eS3,eS4,eM1,eM2,eM3,eM4,e3,
    ← partialU_partialV_comm hfvv2 hD hp (hcl p hp),
    ← partialU_partialV_comm hfv2 hD hp (hcl p hp),
    ← partialU_partialV_comm hrv2 hD hp (hcl p hp),
    ← partialU_partialV_comm hr2 hD hp (hcl p hp),
    ← partialU_partialV_comm hf2 hD hp (hcl p hp)] at ed
  linarith only [ed]

end CriticalCollapse.Ria279
