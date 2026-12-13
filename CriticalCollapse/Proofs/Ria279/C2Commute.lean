module

public import CriticalCollapse.Proofs.Rij276.WaveDifference

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull

/-- Graph node C2PHI-MAIN, equation (2.9.1) (C2PHI-I L402–416):
the exact v-commuted scalar wave equation, with within-domain Schwarz
at a closure-interior point. No derivative bound is assumed. -/
theorem c2phiMain_commutedWave {D : Set (ℝ × ℝ)} {r f F : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D)
    (hf : ContDiffOn ℝ 3 f D)
    (he : EqOn (fun q => 2*r q*partialU D (partialV D f) q)
      (fun q => F q-partialU D r q*partialV D f q-partialV D r q*partialU D f q) D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hcl : p ∈ closure (interior D))
    (hF : DifferentiableWithinAt ℝ F D p) :
    2*r p*partialU D (partialV D (partialV D f)) p =
      partialV D F p-3*partialV D r p*partialU D (partialV D f) p-
        partialU D (partialV D r) p*partialV D f p-
        partialU D r p*partialV D (partialV D f) p-
        partialV D (partialV D r) p*partialU D f p := by
  have hr2 : ContDiffOn ℝ 2 r D := hr.of_le (by norm_num)
  have hf2 : ContDiffOn ℝ 2 f D := hf.of_le (by norm_num)
  have hfv2 := contDiffOn_partialV (n := 2) hf hD
  have dr := hr.differentiableOn (by norm_num) p hp
  have df := hf.differentiableOn (by norm_num) p hp
  have dru := differentiableWithinAt_partialU hr2 hD hp
  have drv := differentiableWithinAt_partialV hr2 hD hp
  have dfu := differentiableWithinAt_partialU hf2 hD hp
  have dfv := differentiableWithinAt_partialV hf2 hD hp
  have dfuv := differentiableWithinAt_partialU hfv2 hD hp
  have hh := partialV_congr he hp
  rw [partialV_mul (hD p hp) (dr.const_mul 2) dfuv,
    GT03.partialV_const_mul 2 (hD p hp) dr] at hh
  have hs1 := partialV_sub (hD p hp) (hF.sub (dru.mul dfv)) (drv.mul dfu)
  simp only [Pi.sub_def,Pi.mul_def] at hs1
  have hs2 := partialV_sub (hD p hp) hF (dru.mul dfv)
  have hm1 := partialV_mul (hD p hp) dru dfv
  have hm2 := partialV_mul (hD p hp) drv dfu
  simp only [Pi.mul_def] at hs2 hm1 hm2
  rw [hs1,hs2,hm1,hm2,
    ← partialU_partialV_comm hfv2 hD hp hcl,
    ← partialU_partialV_comm hr2 hD hp hcl,
    ← partialU_partialV_comm hf2 hD hp hcl] at hh
  linarith only [hh]

end CriticalCollapse.Ria279
