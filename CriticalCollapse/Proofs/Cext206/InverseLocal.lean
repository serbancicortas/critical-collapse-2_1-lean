module

public import CriticalCollapse.Proofs.Cext206.Normalized
public import CriticalCollapse.Proofs.Ctx202.GaugeData
public import CriticalCollapse.Proofs.CtxSmall2.GaugeInverse

@[expose] public section
namespace CriticalCollapse.Cext206
open Set CentreExt CextO2 CtxGs187 Ctx202 Loc4 Loc4b DoubleNull BdBondi

/-- Graph node CTX-GC(c), actual inverse vertex map
: the inverse local gauge translated to
vertex zero has C² regularity, fixes zero, maps its exact intervals,
and has two-sided first-jet and uniform second-jet bounds from (K).
No chosen compactness constant enters these estimates. -/
theorem ctxGc_translatedInverse_jets {Λ R a K c ℓ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle c (c+ℓ) ⊆ lowerRegion a D) :
    let δ := cnConeLength r c ℓ
    let g := fun x => Function.invFunOn (coneGauge r c ℓ) (Icc c (c+ℓ)) (c+x)-c
    0 < δ ∧ ContDiffOn ℝ 2 g (Icc 0 δ) ∧ g 0 = 0 ∧
      MapsTo g (Icc 0 δ) (Icc 0 ℓ) ∧
      (∀ x ∈ Icc 0 δ, (2*K)⁻¹ ≤ derivWithin g (Icc 0 δ) x ∧
        derivWithin g (Icc 0 δ) x ≤ 2*K) ∧
      (∀ x ∈ Icc 0 δ, |iteratedDerivWithin 2 g (Icc 0 δ) x| ≤
        |geometryBound K a (|Λ|)| *K^3/4) := by
  let Q := centreTriangle c (c+ℓ)
  let I := Icc c (c+ℓ)
  let f := coneGauge r c ℓ
  let fi := Function.invFunOn f I
  let J := f '' I
  let δ := cnConeLength r c ℓ
  let E := Icc (0:ℝ) δ
  let g := fun x => fi (c+x)-c
  have hcb : c < c+ℓ := by linarith
  have hQ := uniqueDiffOn_centreTriangle hcb
  have hQD : Q ⊆ D := fun p hp => (hsub hp).2.2.2
  have hs := hdev.2.2.2.2.2.1
  have hsQ := Model2.isDoubleNullSolution_mono hs hQD hQ
  have hcQ := C3Gauge.loc4Gauge_regularCentre_restrict hs (regularCentre_of_development hdev) hQD hQ
  obtain ⟨hg,hfc,hfb,_,_,_,_,_,_⟩ := C3Gauge.loc4Gauge_transport hcb hsQ hcQ
  change IsIncrDiffeoOn 3 f fi I J at hg
  change f c = c at hfc
  change c < f (c+ℓ) at hfb
  have hδ : 0 < δ := sub_pos.mpr hfb
  have he : c+δ = f (c+ℓ) := by dsimp [δ,cnConeLength]; ring
  have hJ : J = Icc c (c+δ) := by
    rw [he]
    simpa only [hfc] using hg.contDiffOn.continuousOn.image_Icc_of_monotoneOn hcb.le hg.strictMonoOn.monotoneOn
  have hm : MapsTo (fun x : ℝ => c+x) E J := by
    rw [hJ]
    intro x hx
    constructor <;> linarith [hx.1,hx.2]
  have hfi : ContDiffOn ℝ 3 fi J := hg.contDiffOn_inv
  have hgreg : ContDiffOn ℝ 2 g E :=
    ((hfi.of_le (by norm_num)).comp (contDiffOn_const.add contDiffOn_id) hm).sub contDiffOn_const
  have hi0 : fi c = c := by
    have hh := hg.leftInvOn (show c ∈ I from ⟨le_rfl,hcb.le⟩)
    rwa [hfc] at hh
  have hg0 : g 0 = 0 := by dsimp [g]; rw [add_zero,hi0]; ring
  have hgmap : MapsTo g E (Icc 0 ℓ) := by
    intro x hx
    have hi := hg.mapsTo_inv (hm hx)
    constructor <;> dsimp [g] <;> linarith [hi.1,hi.2]
  have hfirst : EqOn (derivWithin g E) (fun x => derivWithin fi J (c+x)) E := by
    intro x hx
    have hlin : HasDerivWithinAt (fun x : ℝ => c+x) 1 E x := by
      simpa using (hasDerivWithinAt_id x E).const_add c
    have hh := ((hfi.differentiableOn (by norm_num) _ (hm hx)).hasDerivWithinAt.comp
      (h := fun x : ℝ => c+x) x hlin hm).sub_const c
    have hh' : HasDerivWithinAt g (derivWithin fi J (c+x)) E x := by
      simpa only [Function.comp_def,mul_one] using hh
    exact hh'.derivWithin (uniqueDiffOn_Icc hδ x hx)
  have hsecond : ∀ x ∈ E, iteratedDerivWithin 2 g E x = iteratedDerivWithin 2 fi J (c+x) := by
    intro x hx
    rw [iteratedDerivWithin_succ,iteratedDerivWithin_one,derivWithin_congr hfirst (hfirst hx)]
    have hlin : HasDerivWithinAt (fun x : ℝ => c+x) 1 E x := by
      simpa using (hasDerivWithinAt_id x E).const_add c
    have hdf : ContDiffOn ℝ 2 (derivWithin fi J) J := hfi.derivWithin hg.uniqueDiffOn' (by norm_num)
    have hh := (hdf.differentiableOn (by norm_num) _ (hm hx)).hasDerivWithinAt.comp
      (h := fun x : ℝ => c+x) x hlin hm
    simpa only [Function.comp_def,mul_one,iteratedDerivWithin_succ,iteratedDerivWithin_zero] using
      hh.derivWithin (uniqueDiffOn_Icc hδ x hx)
  have hK1 := ctxPersStep0_one_le_K hdev ha hb
  have hK : 0 < K := by linarith
  have hj := CtxSmall2.ctxPersStep0_inverseGauge_jets ha hdev hb hcb hsub
  change ∀ y ∈ J, |derivWithin fi J y| ≤ K/2 ∧
    |iteratedDerivWithin 2 fi J y| ≤ |geometryBound K a (|Λ|)| *K^3/4 at hj
  have hfjet := ctxPersStep0_localGauge_jets hdev hb hcb hsub
  refine ⟨hδ,hgreg,hg0,hgmap,?_,?_⟩
  · intro x hx
    rw [hfirst hx]
    have hy : c+x ∈ J := hm hx
    refine ⟨?_,(le_abs_self _).trans ((hj _ hy).1.trans (by linarith))⟩
    change (2*K)⁻¹ ≤ derivWithin fi J (c+x)
    rw [hg.derivWithin_inv_eq (by norm_num) hy]
    have hpos := hg.derivWithin_pos (by norm_num) (hg.mapsTo_inv hy)
    exact inv_anti₀ hpos (by exact (hfjet.2.2.1 _ (hg.mapsTo_inv hy)).2.2)
  · intro x hx
    rw [hsecond x hx]
    exact (hj _ (hm hx)).2

end CriticalCollapse.Cext206
