module

public import CriticalCollapse.Proofs.BdFam.Families

@[expose] public section

namespace CriticalCollapse.BdFam.Full

open Set Gt36

/-- Graph node RIIE1-BD, consumed by BD-K/BD-GBAR/BD-NPHI
(manuscript L.2616–2621): the six printed rows are precisely the eight
k-family cases together with the two order-zero rows. This equivalence
preserves every term, multiplier, exponent and radial order. -/
theorem printedDifferences_iff
    {D De : Set (ℝ × ℝ)} {Omega2 r phi Omega2e re phie : ℝ × ℝ → ℝ}
    {p pe : ℝ × ℝ} {C eps eta alpha : ℝ} :
    ((∀ i : Fin 3,
      |(BdBondi.radial De re)^[i.val] (bondiGamma De Omega2e re) pe -
        (BdBondi.radial D r)^[i.val] (bondiGamma D Omega2 r) p| ≤
        C * eps * |p.1| ^ (-2 - (i.val : ℝ) - eta) +
          C * eps * |p.2| * |p.1| ^ (-10 : ℝ)) ∧
    |bondiGammabar De re pe - bondiGammabar D r p| ≤
      C * eps * |p.1| ^ (2 - eta) ∧
    (∀ j : Fin 2,
      |(BdBondi.radial De re)^[j.val + 1] (bondiGammabar De re) pe -
        (BdBondi.radial D r)^[j.val + 1] (bondiGammabar D r) p| ≤
        C * eps * |p.1| ^ (-(j.val + 1 : ℝ) - eta) +
          C * eps * |p.2| * |p.1| ^ (-10 : ℝ)) ∧
    (∀ j : Fin 2,
      |(BdBondi.radial De re)^[j.val + 1] phie pe -
        (1 - eps) * (BdBondi.radial D r)^[j.val + 1] phi p| ≤
        C * eps * |p.1| ^ (-(j.val + 1 : ℝ) - eta) +
          C * eps * |p.2| * |p.1| ^ (-10 : ℝ)) ∧
    |partialU De phie pe - (1 - eps) * partialU D phi p| ≤
      C * eps * |p.1| ^ (1 - alpha - eta) ∧
    |BdBondi.radial De re (partialU De phie) pe -
      (1 - eps) * BdBondi.radial D r (partialU D phi) p| ≤
      C * eps * |p.1| ^ (-2 - eta) + C * eps * |p.2| * |p.1| ^ (-10 : ℝ)) ↔
    ((∀ q : KFamily,
      |q.value De Omega2e re phie pe - q.scale eps * q.value D Omega2 r phi p| ≤
        C * eps * |p.1| ^ (-q.weight - eta) +
          C * eps * |p.2| * |p.1| ^ (-10 : ℝ)) ∧
    |bondiGammabar De re pe - bondiGammabar D r p| ≤ C * eps * |p.1| ^ (2 - eta) ∧
    |partialU De phie pe - (1 - eps) * partialU D phi p| ≤
      C * eps * |p.1| ^ (1 - alpha - eta)) := by
  constructor
  · rintro ⟨hg, hb, hbr, hp, hn, hnr⟩
    refine ⟨?_, hb, hn⟩
    intro q
    cases q with
    | gamma i =>
      simpa only [KFamily.value, KFamily.scale, KFamily.weight, one_mul,
        neg_add_rev, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hg i
    | gammabar j =>
      simpa only [KFamily.value, KFamily.scale, KFamily.weight, one_mul] using hbr j
    | scalar j =>
      simpa only [KFamily.value, KFamily.scale, KFamily.weight] using hp j
    | radialNull =>
      simpa only [KFamily.value, KFamily.scale, KFamily.weight] using hnr
  · rintro ⟨h, hb, hn⟩
    refine ⟨?_, hb, ?_, ?_, hn, ?_⟩
    · intro i
      simpa only [KFamily.value, KFamily.scale, KFamily.weight, one_mul,
        neg_add_rev, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h (.gamma i)
    · intro j
      simpa only [KFamily.value, KFamily.scale, KFamily.weight, one_mul] using h (.gammabar j)
    · intro j
      simpa only [KFamily.value, KFamily.scale, KFamily.weight] using h (.scalar j)
    · simpa only [KFamily.value, KFamily.scale, KFamily.weight] using h .radialNull

end CriticalCollapse.BdFam.Full
