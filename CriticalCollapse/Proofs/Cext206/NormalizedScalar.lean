module

public import CriticalCollapse.Proofs.Cext206.GaugeScalar
public import CriticalCollapse.Proofs.Cext206.GaugeSlopes
public import CriticalCollapse.Proofs.Cext206.Normalized
public import CriticalCollapse.Proofs.Cext206.TopWords
public import CriticalCollapse.Proofs.Znorm186.WordSizes

@[expose] public section
namespace CriticalCollapse.Cext206
open Set CentreExt CextO CextO2 CtxGs187 Ctx202 Loc4 Loc4b DoubleNull Znorm186 ReadyD179
open scoped ENNReal

/-- Graph node CTX-NEAR / CTX-GC(d):
finite source model top₂ gives finite normalized scalar Z₂ on the actual
local image domain. Gauge regularity, inverse slope bounds, all weighted
pair subdivisions and the canonical-to-ordered derivative bridge are
proved internally. No global smoothness or extra C⁴ gauge is assumed. -/
theorem ctxNear_normalizedScalarTwo_finite {Λ R c ℓ α : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hℓ : 0 < ℓ)
    (hsub : centreTriangle c (c+ℓ) ⊆ D) (hα : 1/2 ≤ α ∧ α ≤ 1)
    (hfin : topTwo α (rhoTDomain (centreTriangle c (c+ℓ)))
      (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) < ⊤) :
    zTop 2 α (rhoTDomain (cnNullDomain r c ℓ)) (cnTriple Ω r φ c ℓ).2.2 < ⊤ := by
  let Q := centreTriangle c (c+ℓ)
  let I := Icc c (c+ℓ)
  let f := coneGauge r c ℓ
  let fi := Function.invFunOn f I
  let Db := cnNullDomain r c ℓ
  let δ := cnConeLength r c ℓ
  have hcb : c < c+ℓ := by linarith
  have hQ := uniqueDiffOn_centreTriangle hcb
  have hs := hdev.2.2.2.2.2.1
  have hsQ := Model2.isDoubleNullSolution_mono hs hsub hQ
  have hcQ := C3Gauge.loc4Gauge_regularCentre_restrict hs
    (regularCentre_of_development hdev) hsub hQ
  obtain ⟨hg,hfc,hfb,_,_,htri,_,_,_⟩ := C3Gauge.loc4Gauge_transport hcb hsQ hcQ
  change IsIncrDiffeoOn 3 f fi I (f '' I) at hg
  change f c = c at hfc
  change c < f (c+ℓ) at hfb
  have hδ : 0 < δ := sub_pos.mpr hfb
  have hcd : c+δ = f (c+ℓ) := by dsimp [δ,cnConeLength]; ring
  have hJ : f '' I = Icc c (c+δ) := by
    rw [hcd]
    simpa only [hfc] using hg.contDiffOn.continuousOn.image_Icc_of_monotoneOn hcb.le hg.strictMonoOn.monotoneOn
  have hgi : IsIncrDiffeoOn 3 fi f (Icc c (c+δ)) I := by
    rw [← hJ]
    exact hg.symm
  change Db = centreTriangle c (f (c+ℓ)) at htri
  have hDb : Db = centreTriangle c (c+δ) := by rw [hcd]; exact htri
  have hbox : Q ⊆ I ×ˢ I := fun p hp =>
    ⟨⟨hp.1,hp.2.1.trans hp.2.2⟩,⟨hp.1.trans hp.2.1,hp.2.2⟩⟩
  have hboxb : Db ⊆ Icc c (c+δ) ×ˢ Icc c (c+δ) := by
    rw [hDb]
    exact fun p hp => ⟨⟨hp.1,hp.2.1.trans hp.2.2⟩,⟨hp.1.trans hp.2.1,hp.2.2⟩⟩
  have himg : Q = (fun p : ℝ × ℝ => (fi p.1,fi p.2)) '' Db := by
    apply Subset.antisymm
    · intro p hp
      refine ⟨(f p.1,f p.2),⟨p,hp,rfl⟩,?_⟩
      simp only [hg.leftInvOn (hbox hp).1,hg.leftInvOn (hbox hp).2,Prod.mk.eta]
    · rintro p ⟨q,⟨s,hs,rfl⟩,rfl⟩
      change (fi (f s.1),fi (f s.2)) ∈ Q
      simpa only [hg.leftInvOn (hbox hs).1,hg.leftInvOn (hbox hs).2,Prod.mk.eta] using hs
  obtain ⟨C,hC,hslopes⟩ := Gauge3.ctxGc_compact_slopes hgi
  have hmodel : c3xWeightedDerivativeSize 2 α (rhoTDomain Q) (pullbackRhoT φ) < ⊤ :=
    (topTwo_scalar_weightedSize_le (uniqueDiffOn_rhoTDomain hQ)
      (fun p hp => by
        have hh : (rhoTDomain Q) = Loc4.deltaJ c ℓ := C3Gauge.loc4Gauge_deltaJ c ℓ
        rw [hh] at hp ⊢
        exact Loc4b.subset_closure_interior_deltaJ c hℓ hp)
      (contDiffOn_pullbackRhoT hsQ.2.2.2.2.1)).trans_lt hfin
  have hbar := Gauge3.ctxGc_scalarTwo_of_convex hα.1 hα.2 hgi hslopes
    (hDb ▸ convex_centreTriangle c (c+δ))
    (hDb ▸ LocPos.isCompact_centreTriangle c (c+δ))
    (hDb ▸ uniqueDiffOn_centreTriangle (by linarith : c < c+δ))
    (fun p hp => by rw [hDb] at hp; exact hp.2.1) hQ hboxb himg
    (φb := cnField r c ℓ φ) (fun p hp => rfl) hsQ.2.2.2.2.1 hmodel
  simpa only [weightedSize_eq_zTop,cnTriple] using hbar

end CriticalCollapse.Cext206
