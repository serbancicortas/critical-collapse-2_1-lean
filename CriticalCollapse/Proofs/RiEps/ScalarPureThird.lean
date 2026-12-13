module

public import CriticalCollapse.Proofs.RiEps.FiniteMixed
public import CriticalCollapse.Proofs.RiBoot.Transport

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-HU (RIEOPEN-CLOSE T3, §3.7): twice commuting
the actual scalar equation gives the third-u transport equation at
positive radius. Its highest mixed jet is justified by the equation's
local C2 regularity, without a C4 scalar assumption. -/
theorem scalarWave_thirdU_equation
    {D : Set (ℝ × ℝ)} {r phi : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hclosure : D ⊆ closure (interior D))
    (hr : ContDiffOn ℝ 3 r D) (hf : ContDiffOn ℝ 3 phi D)
    (heq : ∀ q ∈ D, 2*r q*partialU D (partialV D phi) q+
      partialU D r q*partialV D phi q+partialV D r q*partialU D phi q = 0)
    {p : ℝ × ℝ} (hp : p ∈ D) (hrp : r p ≠ 0) :
    2*r p*partialU D (partialU D (partialU D (partialV D phi))) p+
      partialV D r p*partialU D (partialU D (partialU D phi)) p =
      -4*partialU D (partialU D r) p*partialU D (partialV D phi) p-
      5*partialU D r p*partialU D (partialU D (partialV D phi)) p-
      partialU D (partialU D (partialU D r)) p*partialV D phi p-
      partialU D (partialU D (partialV D r)) p*partialU D phi p-
      2*partialU D (partialV D r) p*partialU D (partialU D phi) p := by
  let M := partialU D (partialV D phi)
  let Z := partialU D M
  let Y := partialU D (partialU D phi)
  have hrU : ContDiffOn ℝ 2 (partialU D r) D := contDiffOn_partialU hr hD
  have hrV : ContDiffOn ℝ 2 (partialV D r) D := contDiffOn_partialV hr hD
  have hfU : ContDiffOn ℝ 2 (partialU D phi) D := contDiffOn_partialU hf hD
  have hfV : ContDiffOn ℝ 2 (partialV D phi) D := contDiffOn_partialV hf hD
  have hY : ContDiffOn ℝ 1 Y D := contDiffOn_partialU hfU hD
  have hM := scalarMixed_contDiffWithinAt hD hr hf heq hp hrp
  have hZ : ContDiffWithinAt ℝ 1 Z D p :=
    hM.fderivWithin_right_apply (m := 1) (k := fun _ : ℝ × ℝ => (1,0))
      contDiffWithinAt_const hD (by norm_num) hp
  have hT2 : EqOn (fun q => 2*r q*Z q+partialV D r q*Y q+
      3*partialU D r q*M q+partialU D (partialU D r) q*partialV D phi q+
      partialU D (partialV D r) q*partialU D phi q) (fun _ => 0) D := by
    intro q hq
    have hs : EqOn (partialU D (partialV D phi)) (partialV D (partialU D phi)) D :=
      fun z hz => partialU_partialV_comm (hf.of_le (by norm_num)) hD hz (hclosure hz)
    have hswap : Z q = partialV D Y q := by
      change partialU D (partialU D (partialV D phi)) q = _
      rw [partialU_congr hs hq,partialU_partialV_comm hfU hD hq (hclosure hq)]
    have H := scalarWave_commutedU hD hclosure (hr.of_le (by norm_num)) hf heq hq
    change 2*r q*Z q+partialV D r q*Y q+3*partialU D r q*M q+
      partialU D (partialU D r) q*partialV D phi q+
      partialU D (partialV D r) q*partialU D phi q = 0
    rw [hswap]
    dsimp only [M,Y]
    linarith only [H]
  have dr := (hr.differentiableOn (by norm_num)) p hp
  have dru := (hrU.differentiableOn (by norm_num)) p hp
  have drv := (hrV.differentiableOn (by norm_num)) p hp
  have druu := differentiableWithinAt_partialU hrU hD hp
  have druv := differentiableWithinAt_partialU hrV hD hp
  have dfu := (hfU.differentiableOn (by norm_num)) p hp
  have dfv := (hfV.differentiableOn (by norm_num)) p hp
  have dM := hM.differentiableWithinAt (by norm_num)
  have dZ := hZ.differentiableWithinAt (by norm_num)
  have dY := (hY.differentiableOn (by norm_num)) p hp
  have H := partialU_eq_of_hasFDerivWithinAt
    ((((((dr.hasFDerivWithinAt.const_mul 2).mul dZ.hasFDerivWithinAt).add
      (drv.hasFDerivWithinAt.mul dY.hasFDerivWithinAt)).add
      ((dru.hasFDerivWithinAt.const_mul 3).mul dM.hasFDerivWithinAt)).add
      (druu.hasFDerivWithinAt.mul dfv.hasFDerivWithinAt)).add
      (druv.hasFDerivWithinAt.mul dfu.hasFDerivWithinAt)) (hD p hp)
  change partialU D (fun q => 2*r q*Z q+partialV D r q*Y q+
      3*partialU D r q*M q+partialU D (partialU D r) q*partialV D phi q+
      partialU D (partialV D r) q*partialU D phi q) p = _ at H
  have h0 : partialU D (fun _ => (0 : ℝ)) p = 0 := by simp [partialU]
  rw [partialU_congr hT2 hp,h0] at H
  simp only [add_apply,smul_apply,smul_eq_mul] at H
  dsimp only [M,Z,Y,partialU] at H ⊢
  linarith only [H]

/-- Graph node RIE-HU (RIEOPEN-CLOSE T3): the actual highest
pure-u scalar jet has the transport derivative on every positive-radius
interior slice. The conclusion uses HasDerivAt rather than assuming
full differentiability of a third scalar jet. -/
theorem scalarWave_thirdU_slice
    {D : Set (ℝ × ℝ)} {r phi : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hclosure : D ⊆ closure (interior D))
    (hr : ContDiffOn ℝ 3 r D) (hf : ContDiffOn ℝ 3 phi D)
    (heq : ∀ q ∈ D, 2*r q*partialU D (partialV D phi) q+
      partialU D r q*partialV D phi q+partialV D r q*partialU D phi q = 0)
    (hrp : ∀ q ∈ interior D, r q ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ interior D) :
    HasDerivAt (fun t => partialU D (partialU D (partialU D phi)) (p.1,t))
      (partialU D (partialU D (partialU D (partialV D phi))) p) p.2 := by
  exact thirdU_slice_of_mixed_regular hD hclosure hf
    (fun q hq => scalarMixed_contDiffWithinAt hD hr hf heq (interior_subset hq) (hrp q hq)) hp

end CriticalCollapse.RiEps
