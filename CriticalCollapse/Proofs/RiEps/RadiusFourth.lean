module

public import CriticalCollapse.Proofs.Ria279.F2Products
public import CriticalCollapse.Proofs.RiEps.GammaMixedSource

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-HU ( §4, pure-v completion):
the literal fourth-radius identity follows by twice differentiating the
primitive Ray-v equation with finite C4 radius and C3 scalar/log-lapse.
The log-lapse estimates may have their corrected anomaly terms. -/
theorem radiusFourthV_of_ray
    {D : Set (ℝ × ℝ)} {r phi L : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 4 r D)
    (hphi : ContDiffOn ℝ 3 phi D) (hL : ContDiffOn ℝ 3 L D)
    (heq : EqOn (partialV D (partialV D r))
      (fun q => partialV D r q*partialV D L q-r q*(partialV D phi q)^2) D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D (partialV D (partialV D r))) p =
      partialV D (partialV D (partialV D r)) p*partialV D L p+
      2*partialV D (partialV D r) p*partialV D (partialV D L) p+
      partialV D r p*partialV D (partialV D (partialV D L)) p-
      partialV D (partialV D r) p*(partialV D phi p)^2-
      4*partialV D r p*partialV D phi p*partialV D (partialV D phi) p-
      2*r p*((partialV D (partialV D phi) p)^2+
        partialV D phi p*partialV D (partialV D (partialV D phi)) p) := by
  let a := partialV D phi
  have hr2 : ContDiffOn ℝ 2 r D := hr.of_le (by norm_num)
  have hp2 : ContDiffOn ℝ 2 (partialV D r) D :=
    (contDiffOn_partialV (n := 3) hr hD).of_le (by norm_num)
  have ha2 : ContDiffOn ℝ 2 a D := contDiffOn_partialV hphi hD
  have hLv2 : ContDiffOn ℝ 2 (partialV D L) D := contDiffOn_partialV hL hD
  have heV : EqOn (partialV D (partialV D (partialV D r)))
      (partialV D (fun q => partialV D r q*partialV D L q-r q*(a q)^2)) D :=
    fun q hq => partialV_congr heq hq
  have hsq : partialV D (partialV D (fun q => (a q)^2)) p =
      2*(partialV D a p)^2+2*a p*partialV D (partialV D a) p := by
    have hh := Ria279.ribF2_secondProduct hD ha2 ha2 hp
    simpa only [pow_two] using hh.trans (by ring)
  rw [partialV_congr heV hp,
    Ria279.ribLapse2_second_sub hD (hp2.mul hLv2) (hr2.mul (ha2.pow 2)) hp,
    Ria279.ribF2_secondProduct hD hp2 hLv2 hp,
    Ria279.ribF2_secondProduct hD hr2 (ha2.pow 2) hp,
    partialV_sq (hD p hp) ((ha2.differentiableOn (by norm_num)) p hp),hsq]
  dsimp only [a]
  ring

end CriticalCollapse.RiEps
