module

public import CriticalCollapse.Proofs.RiEps.DifferenceTransport

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.2): the complete five-term
u derivative of the actual source forcing. This identity follows from
finite C2 radius/C3 scalar regularity and the frozen within derivatives;
it is not assumed as an extra difference-equation hypothesis. -/
theorem scalarDifferenceForcing_partialU
    {D : Set (ℝ × ℝ)} {r rE phi : ℝ × ℝ → ℝ} {eps : ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D)
    (hrE : ContDiffOn ℝ 2 rE D) (hphi : ContDiffOn ℝ 3 phi D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    let dr := radiusDifference r rE
    let ps := fun q => (1-eps)*phi q
    partialU D (scalarDifferenceForcing D r rE phi eps) p =
      -(3*partialU D dr p*partialU D (partialV D ps) p+
        2*dr p*partialU D (partialU D (partialV D ps)) p+
        partialU D (partialU D dr) p*partialV D ps p+
        partialU D (partialV D dr) p*partialU D ps p+
        partialV D dr p*partialU D (partialU D ps) p) := by
  intro dr ps
  have hDr : ContDiffOn ℝ 2 dr D := hrE.sub hr
  have hs : ContDiffOn ℝ 3 ps D := contDiffOn_const.mul hphi
  have hs2 : ContDiffOn ℝ 2 ps D := hs.of_le (by norm_num)
  have hsv : ContDiffOn ℝ 2 (partialV D ps) D := contDiffOn_partialV hs hD
  have dd := (hDr.differentiableOn (by norm_num)) p hp
  have ddu := differentiableWithinAt_partialU hDr hD hp
  have ddv := differentiableWithinAt_partialV hDr hD hp
  have dsu := differentiableWithinAt_partialU hs2 hD hp
  have dsv := differentiableWithinAt_partialV hs2 hD hp
  have dsuv := differentiableWithinAt_partialU hsv hD hp
  have hd := ((((dd.hasFDerivWithinAt.const_mul 2).mul dsuv.hasFDerivWithinAt).add
    (ddu.hasFDerivWithinAt.mul dsv.hasFDerivWithinAt)).add
      (ddv.hasFDerivWithinAt.mul dsu.hasFDerivWithinAt)).neg
  have he := partialU_eq_of_hasFDerivWithinAt hd (hD p hp)
  change partialU D (scalarDifferenceForcing D r rE phi eps) p = _ at he
  rw [he]
  simp only [add_apply,neg_apply,smul_apply,smul_eq_mul]
  change -(2*dr p*partialU D (partialU D (partialV D ps)) p+
    partialU D (partialV D ps) p*(2*partialU D dr p)+
    (partialU D dr p*partialU D (partialV D ps) p+
      partialV D ps p*partialU D (partialU D dr) p)+
    (partialV D dr p*partialU D (partialU D ps) p+
      partialU D ps p*partialU D (partialV D dr) p)) = _
  ring

end CriticalCollapse.RiEps
