module

public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Model.IsDoubleNullSolution

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-HU (RIEOPEN-CLOSE §2.4, T2): differentiate the scalar
wave equation once in u and derive the required third-order commutation
from finite C3 regularity. The derivatives are the frozen within-domain
operators, including at boundary points accumulated by the interior. -/
theorem scalarWave_commutedU
    {D : Set (ℝ × ℝ)} {r phi : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hclosure : D ⊆ closure (interior D))
    (hr : ContDiffOn ℝ 2 r D) (hphi : ContDiffOn ℝ 3 phi D)
    (heq : ∀ q ∈ D,
      2*r q*partialU D (partialV D phi) q +
        partialU D r q*partialV D phi q + partialV D r q*partialU D phi q = 0)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    2*r p*partialV D (partialU D (partialU D phi)) p +
      partialV D r p*partialU D (partialU D phi) p =
      -3*partialU D r p*partialU D (partialV D phi) p -
        partialU D (partialU D r) p*partialV D phi p -
        partialU D (partialV D r) p*partialU D phi p := by
  have hphi2 : ContDiffOn ℝ 2 phi D := hphi.of_le (by norm_num)
  have hphiu : ContDiffOn ℝ 2 (partialU D phi) D :=
    contDiffOn_partialU (n := 2) (hphi.of_le (by norm_num)) hD
  have hphiv : ContDiffOn ℝ 2 (partialV D phi) D :=
    contDiffOn_partialV (n := 2) (hphi.of_le (by norm_num)) hD
  have dr := (hr.differentiableOn (by norm_num)) p hp
  have dru := differentiableWithinAt_partialU hr hD hp
  have drv := differentiableWithinAt_partialV hr hD hp
  have dpu := differentiableWithinAt_partialU hphi2 hD hp
  have dpv := differentiableWithinAt_partialV hphi2 hD hp
  have dpuv := differentiableWithinAt_partialU hphiv hD hp
  have hswap : EqOn (partialU D (partialV D phi)) (partialV D (partialU D phi)) D := by
    intro q hq
    exact partialU_partialV_comm hphi2 hD hq (hclosure hq)
  have hthird : partialU D (partialU D (partialV D phi)) p =
      partialV D (partialU D (partialU D phi)) p := by
    rw [partialU_congr hswap hp]
    exact partialU_partialV_comm hphiu hD hp (hclosure hp)
  have hzero : partialU D (fun q =>
      2*r q*partialU D (partialV D phi) q +
        partialU D r q*partialV D phi q + partialV D r q*partialU D phi q) p = 0 := by
    rw [partialU_congr heq hp]
    simp [partialU]
  have hderiv := ((((dr.hasFDerivWithinAt.const_mul 2).mul dpuv.hasFDerivWithinAt).add
    (dru.hasFDerivWithinAt.mul dpv.hasFDerivWithinAt)).add
      (drv.hasFDerivWithinAt.mul dpu.hasFDerivWithinAt))
  have hcalc := partialU_eq_of_hasFDerivWithinAt hderiv (hD p hp)
  change partialU D (fun q =>
      2*r q*partialU D (partialV D phi) q +
        partialU D r q*partialV D phi q + partialV D r q*partialU D phi q) p = _ at hcalc
  rw [hzero] at hcalc
  simp only [add_apply, smul_apply,
    smul_eq_mul] at hcalc
  change 0 = 2*r p*partialU D (partialU D (partialV D phi)) p +
    partialU D (partialV D phi) p*(2*partialU D r p) +
    (partialU D r p*partialU D (partialV D phi) p +
      partialV D phi p*partialU D (partialU D r) p) +
    (partialV D r p*partialU D (partialU D phi) p +
      partialU D phi p*partialU D (partialV D r) p) at hcalc
  rw [hthird] at hcalc
  nlinarith

/-- Graph node RIE-HU (RIEOPEN-CLOSE §2.4, T2): the commuted identity for
an actual frozen classical C3 double-null solution, without an assumed
commuted equation or a commutation premise. -/
theorem scalarWave_commutedU_of_solution
    {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {Lambda : ℝ}
    (hsol : IsDoubleNullSolution 3 Lambda D O r phi)
    (hclosure : D ⊆ closure (interior D)) {p : ℝ × ℝ} (hp : p ∈ D) :
    2*r p*partialV D (partialU D (partialU D phi)) p +
      partialV D r p*partialU D (partialU D phi) p =
      -3*partialU D r p*partialU D (partialV D phi) p -
        partialU D (partialU D r) p*partialV D phi p -
        partialU D (partialV D r) p*partialU D phi p := by
  apply scalarWave_commutedU hsol.2.1 hclosure
    (hsol.2.2.2.1.of_le (by norm_num)) hsol.2.2.2.2.1 _ hp
  intro q hq
  have he := (hsol.2.2.2.2.2.2 q hq).1
  linarith

end CriticalCollapse.RiEps
