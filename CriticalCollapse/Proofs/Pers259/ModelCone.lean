module

public import CriticalCollapse.Proofs.Pers259.ConeTrace
public import CriticalCollapse.Proofs.Pers259.HolderGlue
public import CriticalCollapse.Proofs.Cext206.JFar

@[expose] public section
namespace CriticalCollapse.Pers259
open Set CentreExt CextO CextO2 CextO3 BdBondi DoubleNull ZClass
open scoped ENNReal

/-- Graph node GT-CT-PERS-L#J-open, O3: finite model
top₂ supplies a finite third cone-radius Hölder jet on any contained outgoing segment. -/
theorem vertical_radius_holder_of_topTwo {D : Set (ℝ × ℝ)} {I : Set ℝ}
    {ω r φ : ℝ × ℝ → ℝ} {u α : ℝ}
    (hD : UniqueDiffOn ℝ D) (hint : D ⊆ closure (interior D)) (hI : UniqueDiffOn ℝ I)
    (hr : ContDiffOn ℝ 3 r D) (hmap : ∀ x ∈ I, (u,x) ∈ D) (hα : 1/2 ≤ α)
    (hfin : topTwo α (rhoTDomain D) ω (pullbackRhoT r) φ < ⊤) :
    holderSemi1 (α-1/2) I (iteratedDerivWithin 3 (fun v => r (u,v)) I) < ⊤ := by
  let C := (topTwo α (rhoTDomain D) ω (pullbackRhoT r) φ).toReal
  have hTop : topTwo α (rhoTDomain D) ω (pullbackRhoT r) φ ≤ ENNReal.ofReal C :=
    le_of_eq (ENNReal.ofReal_toReal hfin.ne).symm
  apply (vertical_third_holder_of_canonical (A := rhoTDomain D) (C := C) hD hint hI hr hmap
    (fun x hx => by change rhoTInv (rhoTMap (u,x)) ∈ D; rw [rhoTInv_rhoTMap]; exact hmap x hx)
    (sub_nonneg.mpr hα) ENNReal.toReal_nonneg ?_).trans_lt ENNReal.ofReal_lt_top
  intro i
  exact ((topTwo_holder_components_le (α := α)).2.2 i).trans hTop

/-- Graph node GT-CT-PERS-L#J-open, O3: the third
model cone-radius derivative is Hölder through the proposed far endpoint. The old and far
bounds are glued on the cone; no bound on the entire restarted triangle is assumed. -/
theorem gtCtPersL_jOpen_model_cone_third_holder {Λ R a α K M τ u b : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hα : 1/2 < α ∧ α < 1) (haR : a ≤ 2*R)
    (hτ : τ ∈ Ioo 0 a) (hu : 0 ≤ u) (huτ : u < τ) (hτb : τ < b) (hba : b < a)
    (hfin : truncatedTopTwo α τ Ω r φ < ⊤) :
    holderSemi1 (α-1/2) (Icc u b)
      (iteratedDerivWithin 3 (fun v => r (u,v)) (Icc u b)) < ⊤ := by
  let η := τ-u
  let Q := jOpenFar τ η (b-τ)
  have hη : 0 < η := sub_pos.mpr huτ
  have hητ : η ≤ τ := by dsimp [η]; linarith only [hu]
  have hM : 0 ≤ M := YClass.yNorm_nonneg.trans hNorm
  have hFar := Cext206.jOpenFar_topTwo_finite hdev hfill hb hd hNorm hα hM haR hτ hη hητ
    (sub_pos.mpr hτb) (by linarith only [hba] : τ+(b-τ) < a) hfin
  have hTD : centreTriangle 0 τ ⊆ D := fun p hp =>
    (truncatedTriangle_subset_lowerRegion hdev hfill hτ.2 hp).2.2.2
  have hOld := vertical_radius_holder_of_topTwo (uniqueDiffOn_centreTriangle hτ.1)
    (fun p hp => mem_closure_interior_centreTriangle hτ.1 hp) (uniqueDiffOn_Icc huτ)
    (hdev.2.2.2.2.2.1.2.2.2.1.mono hTD)
    (fun v hv => (show (u,v) ∈ centreTriangle 0 τ from ⟨hu,hv.1,hv.2⟩)) hα.1.le hfin
  have hQD : Q ⊆ D := jOpenFar_subset_development hfill hη.le (by linarith only [hba])
  have hU : UniqueDiffOn ℝ Q :=
    (uniqueDiffOn_Icc (show 0 < τ-η+η/4 by dsimp [η]; linarith only [huτ,hu])).prod
      (uniqueDiffOn_Icc (show τ-η/2 < τ+(b-τ) by linarith only [hη,hτb]))
  have hacc : Q ⊆ closure (interior Q) := CtxHol.ctxHol_rectangle_closure_interior
    (show 0 < τ-η+η/4 by dsimp [η]; linarith only [huτ,hu])
    (show τ-η/2 < τ+(b-τ) by linarith only [hη,hτb])
  have hmapFar : ∀ v ∈ Icc (τ-η/2) b, (u,v) ∈ Q := by
    intro v hv
    exact ⟨⟨hu,by dsimp [η]; linarith only [hη.le]⟩,⟨hv.1,by linarith only [hv.2]⟩⟩
  have hFarTrace := vertical_radius_holder_of_topTwo hU hacc
    (uniqueDiffOn_Icc (show τ-η/2 < b by linarith only [hη,hτb]))
    (hdev.2.2.2.2.2.1.2.2.2.1.mono hQD) hmapFar hα.1.le hFar
  have hfull : ContDiffOn ℝ 3 (fun v => r (u,v)) (Icc u b) :=
    hdev.2.2.2.2.2.1.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun v hv => (truncatedTriangle_subset_lowerRegion hdev hfill hba ⟨hu,hv.1,hv.2⟩).2.2.2)
  have hI := uniqueDiffOn_Icc (show u < b by linarith only [huτ,hτb])
  have h1 : holderSemi1 (α-1/2) (Icc u τ)
      (iteratedDerivWithin 3 (fun v => r (u,v)) (Icc u b)) < ⊤ := by
    apply (holderSemi1_mono_congr (Subset.refl _) ?_ (α-1/2)).trans_lt hOld
    intro v hv
    exact (iteratedWithin_subset (Icc_subset_Icc le_rfl hτb.le)
      (uniqueDiffOn_Icc huτ) hI 3 hfull hv).symm
  have h2 : holderSemi1 (α-1/2) (Icc (τ-η/2) b)
      (iteratedDerivWithin 3 (fun v => r (u,v)) (Icc u b)) < ⊤ := by
    apply (holderSemi1_mono_congr (Subset.refl _) ?_ (α-1/2)).trans_lt hFarTrace
    intro v hv
    exact (iteratedWithin_subset (Icc_subset_Icc (by dsimp [η]; linarith only [huτ]) le_rfl)
      (uniqueDiffOn_Icc (by linarith only [hη,hτb] : τ-η/2 < b)) hI 3 hfull hv).symm
  exact holderSemi1_glue (by linarith only [hα.1])
    (by dsimp [η]; linarith only [huτ]) (by linarith only [hη]) hτb.le h1 h2

end CriticalCollapse.Pers259
