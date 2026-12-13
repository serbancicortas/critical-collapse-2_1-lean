module

public import CriticalCollapse.Proofs.RiEps.EpsilonBondi

@[expose] public section
namespace CriticalCollapse.RiEps
open Set Calc DoubleNull
open scoped ContDiff

/-- Graph node RIE-B01 (RIEPS-CLOSE §5.4, arXiv v1 L.954–955): actual
Bondi first-order identities from classical field regularity and just the
radius equation used in the gammabar identity. The compact chart, inverse,
and field regularity are constructed, not assumed. No other double-null
field equation, centre datum or full solution predicate is needed. -/
theorem bondiFields_first_of_radiusEquation {D : Set (ℝ × ℝ)} {Lambda : ℝ}
    {O r phi : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D)
    (hr : ContDiffOn ℝ 2 r D)
    (hphi : ContDiffOn ℝ 1 phi D)
    (hg : ContDiffOn ℝ 1 (fun q => O q/partialV D r q) D)
    (hRadiusEquation : ∀ q ∈ D,
      2*partialU D (partialV D r) q = Lambda*O q*r q)
    (hcompact : IsCompact D) (hclosure : D ⊆ closure (interior D))
    (hsections : ∀ u : ℝ, ({v : ℝ | (u,v) ∈ D}).OrdConnected)
    (hv : ∀ p ∈ D, 0 < partialV D r p) :
    let chart := Gt36.bondiMap r
    let B := chart '' D
    let inv := Function.invFunOn chart D
    let g := fun p => O p / partialV D r p
    let gb := fun p => -2 * partialU D r p
    let phiB := fun q => phi (inv q)
    let gB := fun q => g (inv q)
    let gbB := fun q => gb (inv q)
    BijOn chart D B ∧
    ContDiffOn ℝ 2 inv B ∧
    ContDiffOn ℝ 1 phiB B ∧ ContDiffOn ℝ 1 gB B ∧ ContDiffOn ℝ 1 gbB B ∧
    ∀ p ∈ D,
      phiB (chart p) = phi p ∧ gB (chart p) = g p ∧ gbB (chart p) = gb p ∧
      partialV B phiB (chart p) = partialV D phi p / partialV D r p ∧
      BondiConv2.bondiN B (gbB (chart p)) phiB (chart p) = partialU D phi p ∧
      partialV B gB (chart p) = partialV D g p / partialV D r p ∧
      partialV B gbB (chart p) = -Lambda * g p * r p := by
  have hc := Gt36.gt36_compact_chart hD hcompact hsections hr hv
  have hmap := (surjOn_image (Gt36.bondiMap r) D).mapsTo_invFunOn
  have hi2 : ContDiffOn ℝ 1 (Function.invFunOn (Gt36.bondiMap r) D)
      (Gt36.bondiMap r '' D) := hc.2.2.2.2.of_le (by norm_num)
  have hpB := hphi.comp hi2 hmap
  have hgB := hg.comp hi2 hmap
  have hb : ContDiffOn ℝ 1 (fun q => -2*partialU D r q) D :=
    contDiffOn_const.mul (contDiffOn_partialU (n := 1) hr hD)
  have hbB := hb.comp hi2 hmap
  refine ⟨hc.1, hc.2.2.2.2, hpB, hgB, hbB, ?_⟩
  intro p hp
  have hpimage := mem_image_of_mem (Gt36.bondiMap r) hp
  have drAt := hr.differentiableOn (by norm_num) p hp
  have hphi := bondiField_first_of_chart hD hc.1.injOn hp drAt (hv p hp).ne'
    (hpB.differentiableOn (by norm_num) _ hpimage)
  have hgamma := bondiField_first_of_chart (f := fun q => O q/partialV D r q) hD hc.1.injOn hp drAt (hv p hp).ne'
    (hgB.differentiableOn (by norm_num) _ hpimage)
  have hbar := bondiField_first_of_chart (f := fun q => -2*partialU D r q) hD hc.1.injOn hp drAt (hv p hp).ne'
    (hbB.differentiableOn (by norm_num) _ hpimage)
  refine ⟨hphi.1, hgamma.1, hbar.1, hphi.2.1, ?_, hgamma.2.1, ?_⟩
  · change BondiConv2.bondiN (Gt36.bondiMap r '' D)
      (Gt36.bondiGammabar D r (Function.invFunOn (Gt36.bondiMap r) D
        (Gt36.bondiMap r p))) _ _ = _
    have hbval : Gt36.bondiGammabar D r
        (Function.invFunOn (Gt36.bondiMap r) D (Gt36.bondiMap r p)) =
        -2 * partialU D r p := hbar.1
    rw [hbval]
    exact hphi.2.2
  · change partialV (Gt36.bondiMap r '' D)
      (fun q => Gt36.bondiGammabar D r (Function.invFunOn (Gt36.bondiMap r) D q))
      (Gt36.bondiMap r p) = _
    change partialV (Gt36.bondiMap r '' D)
      (fun q => -2*partialU D r (Function.invFunOn (Gt36.bondiMap r) D q))
      (Gt36.bondiMap r p) = _
    rw [hbar.2.1]
    rw [GT03.partialV_const_mul _ (hD p hp)
      ((contDiffOn_partialU hD hr).differentiableOn (by norm_num) p hp)]
    rw [Calc.partialV_partialU_comm hD hclosure (hr.of_le (by norm_num)) hp]
    have he := hRadiusEquation p hp
    have hradius : partialU D (partialV D r) p = Lambda / 2 * O p * r p := by
      linarith only [he]
    rw [hradius]
    dsimp only [Gt36.bondiGamma]
    ring


end CriticalCollapse.RiEps
