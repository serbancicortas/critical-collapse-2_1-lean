module

public import CriticalCollapse.Proofs.MgEndB.SourceJetActual
public import CriticalCollapse.Proofs.Mgi284.SharpBCoefficient

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Filter Topology MeasureTheory Mg155 Cont180 Mgd230 Mgp282 Mgh1290 Mgh1o297

/-- Radial jets are invariant under local equality of the within-domain
carriers and equality of the functions on the smaller carrier. -/
theorem source_partialV_transfer {S U : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hfg : EqOn f g S) {q : ℝ × ℝ} (hq : q ∈ S) (hSU : S =ᶠ[𝓝 q] U) :
    partialV S f q = partialV U g q := by
  have he : f =ᶠ[𝓝[S] q] g := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact hfg hp
  unfold partialV
  rw [he.fderivWithin_eq (hfg hq),fderivWithin_congr_set hSU]

/-- H4MG-CLOSE L185–188: both exact radial source formulas on the
actual full Bondi carrier. The off-centre differentiability supplied by
MG-W3V is transported by germs; no third derivative at the centre is used. -/
theorem source_full_radial_identities {k : ℕ} {Λ R a : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hf : ContDiffOn ℝ 3 d (Icc 0 R)) (ha : 0 < a)
    (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p) :
    let U := bondiImage D r a
    let X := bondiX D r φ a
    let w := bondiW D r φ a
    let gb := bondiGamBar D r a
    let B := sourceB U gb
    let ps := psi U w
    ∀ q ∈ BondiS210.bondiImage D r (deltaP a \ centerLine),
      sourceG U gb X q = Real.sqrt q.2 *
        (partialV U (partialV U B) q * X q + 2*partialV U B q*partialV U X q +
          B q*partialV U (partialV U X) q) ∧
      gb q*partialV U (partialV U X) q =
        2*q.2^(-3/2 : ℝ)*partialV U ps q - 4*q.2^(-5/2 : ℝ)*ps q -
          2*(w q-gb q*X q)/q.2^2 - partialV U (partialV U gb) q*X q -
          2*partialV U gb q*partialV U X q := by
  intro U X w gb B ps
  let S := deltaP a \ centerLine
  let V := BondiS210.bondiImage D r S
  let Xo := BondiS210.bondiX D r φ S
  let wo := BondiS210.bondiW D r φ S
  let gbo := BondiS210.bondiGamBar D r S
  let Bo := sourceB V gbo
  have hVU : ∀ q ∈ V, V =ᶠ[𝓝 q] U := fun _ hq => bondiImage_sdiff_eventuallyEq hd hDp hq
  have hX : EqOn Xo X V := fun _ hq => (bondi_sdiff_fields hΛ hd ha hDp hv hq).1
  have hgb : EqOn gbo gb V := fun _ hq => (bondi_sdiff_fields hΛ hd ha hDp hv hq).2.1
  have hgbU : ∀ q ∈ V, partialU V gbo q = partialU U gb q := by
    intro q hq
    have he : gbo =ᶠ[𝓝[V] q] gb := by
      filter_upwards [self_mem_nhdsWithin] with p hp
      exact hgb hp
    unfold partialU
    rw [he.fderivWithin_eq (hgb hq),fderivWithin_congr_set (hVU q hq)]
  have hB : EqOn Bo B V := by intro q hq; dsimp only [Bo,B,sourceB]; rw [hgbU q hq]
  have hBr : EqOn (partialV V Bo) (partialV U B) V :=
    fun q hq => source_partialV_transfer hB hq (hVU q hq)
  have hBrr : EqOn (partialV V (partialV V Bo)) (partialV U (partialV U B)) V :=
    fun q hq => source_partialV_transfer hBr hq (hVU q hq)
  have hXr : EqOn (partialV V Xo) (partialV U X) V :=
    fun q hq => source_partialV_transfer hX hq (hVU q hq)
  have hXrr : EqOn (partialV V (partialV V Xo)) (partialV U (partialV U X)) V :=
    fun q hq => source_partialV_transfer hXr hq (hVU q hq)
  have hreg := mgPsiRegStepA hΛ hd hf hDp (deltaP_past (R := R)) hv (Mixed204.deltaT_uniqueDiffOn ha)
  have hjet := source_third_jet_offCentre hΛ hd hf ha hDp hv
  intro q hq
  have he := hreg.2.1.1 q hq
  have hj := hjet q hq
  have hw := bondiW_sdiff_fields hΛ hd ha hDp hv hq
  have hg := bondi_sdiff_fields hΛ hd ha hDp hv hq
  have hG := (bondiG_sdiff_fields hΛ hd hDp hv hf ha).1 q hq
  dsimp only [U,X,w,gb,B,ps,V,Xo,wo,gbo,Bo,S] at hBrr hX hBr hXr hB hXrr he hj ⊢
  constructor
  · simpa only [hG,hBrr hq,hX hq,hBr hq,hXr hq,hB hq,hXrr hq] using he
  · simpa only [hg.2.1,hXrr hq,hw.2.2.2,hw.2.2.1,hw.1,hg.1,
      hg.2.2.2.2.2.1,hg.2.2.2.2.1,hXr hq] using hj

end CriticalCollapse.MgEndB
