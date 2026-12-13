module

public import CriticalCollapse.Proofs.Ria279.C2Coefficients
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull GarfExact Cont180 Rij276

/-- Graph node C2PHI-MAIN, E5 expansion (C2PHI-I L301–307):
the actual forcing derivative has exactly four terms. The background
first derivatives are the source D0 derivatives; their outgoing
restriction is differentiated within the actual solution domain D. -/
theorem c2phiMain_forcingDerivative {D : Set (ℝ × ℝ)} {Λ c : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hD0 : D ⊆ D0) {p : ℝ × ℝ} (hp : p ∈ D) (hR : radius p ≠ 0) :
    let gU := partialU D0 (phi c)
    let gV := partialV D0 (phi c)
    partialV D (scalarForcing D r c) p =
      -partialV D (scalarP D r) p*gV p-scalarP D r p*partialV D gV p+
        partialV D (scalarQ D r) p*gU p+scalarQ D r p*partialV D gU p := by
  intro gU gV
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have dr := hr2.differentiableOn (by norm_num) p hp
  have drG := (garfExact_radius_jet p).hasFDerivWithinAt (s := D) |>.differentiableWithinAt
  have dru := differentiableWithinAt_partialU hr2 hs.2.1 hp
  have drv := differentiableWithinAt_partialV hr2 hs.2.1 hp
  have dH : DifferentiableWithinAt ℝ (fun q => (r q-radius q)/(2*radius q)) D p :=
    dwa_div (dr.sub drG) (drG.const_mul 2) (mul_ne_zero (by norm_num) hR)
  have dP : DifferentiableWithinAt ℝ (scalarP D r) D p := dH.add (dru.add_const (1/2))
  have dQ : DifferentiableWithinAt ℝ (scalarQ D r) D p := dH.sub (drv.sub_const (1/2))
  have hg2 : ContDiffOn ℝ 2 (phi c) D0 := (garfExact_smooth c).2.of_le (by norm_num)
  have hU1 := (contDiffOn_partialU (n := 1) hg2 (garfExact_solution c 2 le_rfl).2.1).mono hD0
  have hV1 := (contDiffOn_partialV (n := 1) hg2 (garfExact_solution c 2 le_rfl).2.1).mono hD0
  have dgU := hU1.differentiableOn (by norm_num) p hp
  have dgV := hV1.differentiableOn (by norm_num) p hp
  have he : EqOn (scalarForcing D r c) (fun q => scalarQ D r q*gU q-scalarP D r q*gV q) D := by
    intro q _hq
    dsimp only [scalarForcing,scalarP,scalarQ,gU,gV]
    ring
  have hs1 := partialV_sub (hs.2.1 p hp) (dQ.mul dgU) (dP.mul dgV)
  have hm1 := partialV_mul (hs.2.1 p hp) dQ dgU
  have hm2 := partialV_mul (hs.2.1 p hp) dP dgV
  simp only [Pi.mul_def] at hs1 hm1 hm2
  rw [partialV_congr he hp,hs1,hm1,hm2]
  ring

end CriticalCollapse.Ria279
