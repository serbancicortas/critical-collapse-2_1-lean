module

public import CriticalCollapse.Proofs.RiEps.GammaSolutions

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.3): gamma_v=gamma S follows
from the actual Ray-v equation, with S=r phi_v^2/r_v. -/
theorem gamma_partialV_of_solution
    {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {Lambda : ℝ}
    (hs : IsDoubleNullSolution 2 Lambda D O r phi)
    {p : ℝ × ℝ} (hp : p ∈ D) (hP : 0 < partialV D r p) :
    partialV D (fun q => O q/partialV D r q) p =
      (O p/partialV D r p)*(r p*(partialV D phi p)^2/partialV D r p) := by
  have dO : DifferentiableWithinAt ℝ O D p := (hs.2.2.1.differentiableOn (by norm_num)) p hp
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have dP := differentiableWithinAt_partialV hr2 hs.2.1 hp
  have dg := Cont180.dwa_div dO dP hP.ne'
  have hg : 0 < O p/partialV D r p := div_pos (hs.2.2.2.2.2.1 p hp) hP
  have he := Ident.pDvLogGamma_fst hs hp hP.ne'
  change partialV D (fun q => Real.log (O q/partialV D r q)) p = _ at he
  rw [GT03.partialV_log (hs.2.1 p hp) dg hg.ne'] at he
  have hh := congrArg (fun t : ℝ => (O p/partialV D r p)*t) he
  simpa only [mul_inv_cancel_left₀ hg.ne'] using hh

/-- Graph node RIE-BCU ( §4): differentiating
G_v=G S gives the reviewed mixed jet. All swaps of partial derivatives
follow from finite C3 regularity on the closed source domain. -/
theorem gammaTransport_mixedJet
    {D : Set (ℝ × ℝ)} {G S : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hclosure : D ⊆ closure (interior D))
    (hG : ContDiffOn ℝ 3 G D) (hS : ContDiffOn ℝ 2 S D)
    (heq : EqOn (partialV D G) (fun q => G q*S q) D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (partialV D (partialV D G)) p =
      partialU D G p*(partialV D S p+(S p)^2)+
      G p*(partialV D (partialU D S) p+2*S p*partialU D S p) := by
  have hG2 : ContDiffOn ℝ 2 G D := hG.of_le (by norm_num)
  have hGv2 : ContDiffOn ℝ 2 (partialV D G) D := contDiffOn_partialV (n := 2) hG hD
  have dG := (hG.differentiableOn (by norm_num)) p hp
  have dGu := differentiableWithinAt_partialU hG2 hD hp
  have dS := (hS.differentiableOn (by norm_num)) p hp
  have dSu := differentiableWithinAt_partialU hS hD hp
  have heqU : EqOn (partialU D (partialV D G))
      (fun q => partialU D G q*S q+G q*partialU D S q) D := by
    intro q hq
    rw [partialU_congr heq hq,
      partialU_mul (f := G) (g := S) (hD q hq)
        ((hG.differentiableOn (by norm_num)) q hq) ((hS.differentiableOn (by norm_num)) q hq)]
  rw [partialU_partialV_comm hGv2 hD hp (hclosure hp),partialV_congr heqU hp,
    partialV_add (f := fun q => partialU D G q*S q) (g := fun q => G q*partialU D S q)
      (hD p hp) (dGu.mul dS) (dG.mul dSu),
    partialV_mul (f := partialU D G) (g := S) (hD p hp) dGu dS,
    partialV_mul (f := G) (g := partialU D S) (hD p hp) dG dSu,
    ← partialU_partialV_comm hG2 hD hp (hclosure hp),heqU hp,heq hp]
  ring

/-- Graph node RIE-BCU ( §4): the actual gamma
mixed jet identity for a classical C3 solution. Positivity and regularity
of gamma and S are derived from the primitive fields. -/
theorem gamma_mixedJet_of_solution
    {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {Lambda : ℝ}
    (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    (hclosure : D ⊆ closure (interior D))
    (hP : ∀ q ∈ D, 0 < partialV D r q) {p : ℝ × ℝ} (hp : p ∈ D) :
    let G := fun q => O q/partialV D r q
    let S := fun q => r q*(partialV D phi q)^2/partialV D r q
    partialU D (partialV D (partialV D G)) p =
      partialU D G p*(partialV D S p+(S p)^2)+
      G p*(partialV D (partialU D S) p+2*S p*partialU D S p) := by
  dsimp only
  have hR3 : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le (by norm_num)
  have hPv3 : ContDiffOn ℝ 3 (partialV D r) D :=
    contDiffOn_partialV (n := 3) hs.2.2.2.1 hs.2.1
  have hAv2 : ContDiffOn ℝ 2 (partialV D phi) D :=
    contDiffOn_partialV (n := 2) hs.2.2.2.2.1 hs.2.1
  have hG : ContDiffOn ℝ 3 (fun q => O q/partialV D r q) D :=
    hs.2.2.1.div hPv3 (fun q hq => (hP q hq).ne')
  have hS : ContDiffOn ℝ 2 (fun q => r q*(partialV D phi q)^2/partialV D r q) D :=
    ((hR3.of_le (by norm_num)).mul (hAv2.pow 2)).div
      (hPv3.of_le (by norm_num)) (fun q hq => (hP q hq).ne')
  apply gammaTransport_mixedJet hs.2.1 hclosure hG hS _ hp
  have hs2 : IsDoubleNullSolution 2 Lambda D O r phi :=
    ⟨by norm_num,hs.2.1,hs.2.2.1.of_le (by norm_num),hR3,
      hs.2.2.2.2.1.of_le (by norm_num),hs.2.2.2.2.2⟩
  intro q hq
  exact gamma_partialV_of_solution hs2 hq (hP q hq)

end CriticalCollapse.RiEps
