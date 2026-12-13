module

public import CriticalCollapse.Proofs.RiEps.GammaOneN
public import CriticalCollapse.Proofs.RiEps.GammaTransport

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-BCU ( §4): the missing second
radial/one-n gamma representative from the source transport equation.
Both mixed-partial interchanges are proved from finite regularity. -/
theorem gammaTransport_oneN_bound
    {D : Set (ℝ × ℝ)} {G S : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hclosure : D ⊆ closure (interior D))
    (hG : ContDiffOn ℝ 3 G D) (hS : ContDiffOn ℝ 2 S D)
    (heq : EqOn (partialV D G) (fun q => G q*S q) D)
    {p : ℝ × ℝ} (hp : p ∈ D)
    {B U V X P h : ℝ} (hB : 0 ≤ B) (hU : 0 < U) (hV : 0 < V) (hX : 0 ≤ X)
    (hP : 1/4 ≤ P) (hh : |h| ≤ B/V)
    (hg : |G p| ≤ B*X) (hgu : |partialU D G p| ≤ B*X/U)
    (hs : |S p| ≤ B/V) (hsv : |partialV D S p| ≤ B/V^(2 : ℕ))
    (hsu : |partialU D S p| ≤ B/(U*V))
    (hsuv : |partialV D (partialU D S) p| ≤ B/(U*V^(2 : ℕ))) :
    |partialV D (partialU D G) p/P| ≤ 8*B^(2 : ℕ)*X/(U*V) ∧
    |partialV D (partialV D (partialU D G)) p/P^(2 : ℕ)-
      h*partialV D (partialU D G) p/P^(3 : ℕ)| ≤
      (32*B^(2 : ℕ)+176*B^(3 : ℕ))*X/(U*V^(2 : ℕ)) := by
  have hG2 : ContDiffOn ℝ 2 G D := hG.of_le (by norm_num)
  have hGv2 : ContDiffOn ℝ 2 (partialV D G) D := contDiffOn_partialV (n := 2) hG hD
  have hswap : EqOn (partialV D (partialU D G)) (partialU D (partialV D G)) D := by
    intro q hq
    exact (partialU_partialV_comm hG2 hD hq (hclosure hq)).symm
  have hfirst : partialV D (partialU D G) p =
      partialU D G p*S p+G p*partialU D S p := by
    rw [hswap hp,partialU_congr heq hp,
      partialU_mul (f := G) (g := S) (hD p hp)
        ((hG.differentiableOn (by norm_num)) p hp) ((hS.differentiableOn (by norm_num)) p hp)]
  have hsecond : partialV D (partialV D (partialU D G)) p =
      partialU D G p*(partialV D S p+(S p)^(2 : ℕ))+
      G p*(partialV D (partialU D S) p+2*S p*partialU D S p) := by
    rw [partialV_congr hswap hp,← partialU_partialV_comm hGv2 hD hp (hclosure hp)]
    exact gammaTransport_mixedJet hD hclosure hG hS heq hp
  have H := gammaOneN_second_algebra hB hU hV hX hP hh hg hgu hs hsv hsu hsuv
  rw [hfirst,hsecond]
  exact ⟨H.2.2.1,H.2.2.2⟩

/-- Graph node RIE-BCU ( §4): actual solution
specialization of the missing one-n gamma bound. The regularity and gamma
transport equation follow from the primitive C3 solution. The numerical
coefficient bounds come from the restricted BC3/HU rows and S_uv estimate. -/
theorem gammaOneN_nullRepresentatives_of_solution
    {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {Lambda : ℝ}
    (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    (hclosure : D ⊆ closure (interior D))
    (hP : ∀ q ∈ D, 1/4 ≤ partialV D r q) {p : ℝ × ℝ} (hp : p ∈ D)
    {B U V X : ℝ} (hB : 0 ≤ B) (hU : 0 < U) (hV : 0 < V) (hX : 0 ≤ X)
    (hh : |partialV D (partialV D r) p| ≤ B/V)
    (hg : |O p/partialV D r p| ≤ B*X)
    (hgu : |partialU D (fun q => O q/partialV D r q) p| ≤ B*X/U)
    (hS0 : |r p*(partialV D phi p)^(2 : ℕ)/partialV D r p| ≤ B/V)
    (hSv : |partialV D (fun q => r q*(partialV D phi q)^(2 : ℕ)/partialV D r q) p| ≤ B/V^(2 : ℕ))
    (hSu : |partialU D (fun q => r q*(partialV D phi q)^(2 : ℕ)/partialV D r q) p| ≤ B/(U*V))
    (hSuv : |partialV D (partialU D (fun q => r q*(partialV D phi q)^(2 : ℕ)/partialV D r q)) p| ≤
      B/(U*V^(2 : ℕ))) :
    let G := fun q => O q/partialV D r q
    |partialV D (partialU D G) p/partialV D r p| ≤ 8*B^(2 : ℕ)*X/(U*V) ∧
    |partialV D (partialV D (partialU D G)) p/(partialV D r p)^(2 : ℕ)-
      partialV D (partialV D r) p*partialV D (partialU D G) p/(partialV D r p)^(3 : ℕ)| ≤
      (32*B^(2 : ℕ)+176*B^(3 : ℕ))*X/(U*V^(2 : ℕ)) := by
  dsimp only
  have hR3 : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le (by norm_num)
  have hPv3 : ContDiffOn ℝ 3 (partialV D r) D :=
    contDiffOn_partialV (n := 3) hs.2.2.2.1 hs.2.1
  have hAv2 : ContDiffOn ℝ 2 (partialV D phi) D :=
    contDiffOn_partialV (n := 2) hs.2.2.2.2.1 hs.2.1
  have hPn : ∀ q ∈ D, partialV D r q ≠ 0 := fun q hq => ne_of_gt (by linarith only [hP q hq])
  have hG : ContDiffOn ℝ 3 (fun q => O q/partialV D r q) D := hs.2.2.1.div hPv3 hPn
  have hS : ContDiffOn ℝ 2 (fun q => r q*(partialV D phi q)^(2 : ℕ)/partialV D r q) D :=
    ((hR3.of_le (by norm_num)).mul (hAv2.pow 2)).div (hPv3.of_le (by norm_num)) hPn
  have hs2 : IsDoubleNullSolution 2 Lambda D O r phi :=
    ⟨by norm_num,hs.2.1,hs.2.2.1.of_le (by norm_num),hR3,
      hs.2.2.2.2.1.of_le (by norm_num),hs.2.2.2.2.2⟩
  have heq : EqOn (partialV D (fun q => O q/partialV D r q))
      (fun q => (O q/partialV D r q)*(r q*(partialV D phi q)^(2 : ℕ)/partialV D r q)) D := by
    intro q hq
    exact gamma_partialV_of_solution hs2 hq (by linarith only [hP q hq])
  exact gammaTransport_oneN_bound hs.2.1 hclosure hG hS heq hp
    hB hU hV hX (hP p hp) hh hg hgu hS0 hSv hSu hSuv

end CriticalCollapse.RiEps
