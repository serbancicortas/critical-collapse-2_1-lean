module

public import CriticalCollapse.Proofs.Pers259.FarDatum
public import CriticalCollapse.Proofs.Pers259.RepairedDatum

@[expose] public section
namespace CriticalCollapse.Pers259.Repaired
open Set CentreExt CextO CextO2 BdBondi DoubleNull YClass Pers251
open _root_.CriticalCollapse.Inv
open Pers259
open scoped ENNReal

/-- Graph node GT-CT-PERS-L#J-open, O1: the actual datum
on the whole restart cone lies in 𝒴 in the area-radius parametrisation. All old-triangle,
far-rectangle, overlap and inverse-radius premises are discharged from the node hypotheses. -/
theorem gtCtPersL_jOpen_areaRadiusDatum_memY {Λ R a α K M τ u b : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hd : MemY α R d) (hNorm : yNorm α R d ≤ M)
    (hα : 1/2 < α ∧ α < 1) (haR : a ≤ 2*R)
    (hτ : τ ∈ Ioo 0 a) (hu : 0 ≤ u) (huτ : u < τ) (hτb : τ < b) (hba : b < a)
    (hfin : truncatedTopTwo α τ Ω r φ < ⊤)
    (hinj : InjOn (fun v => r (u,v)) (Icc u b))
    (himage : (fun v => r (u,v)) '' Icc u b = Icc 0 (r (u,b))) :
    MemYOn α (r (u,b)) (areaRadiusDatumInterval r φ u b hinj himage) := by
  have hK := gtCtPersL_jOpen_K_pos (hτ.1.trans hτ.2) hdev hfill hb
  have hM : 0 ≤ M := yNorm_nonneg.trans hNorm
  let L := b-u
  let χ : ℝ → ℝ := fun x => r (u,u+x)
  have hL : 0 < L := by dsimp [L]; linarith
  have hmap : ∀ x ∈ Icc (0:ℝ) L, (u,u+x) ∈ lowerRegion a D := by
    intro x hx
    exact truncatedTriangle_subset_lowerRegion hdev hfill hba
      ⟨hu,by linarith [hx.1],by dsimp [L] at hx; linarith [hx.2]⟩
  have hs := hdev.2.2.2.2.2.1
  have hχ : ContDiffOn ℝ 3 χ (Icc 0 L) :=
    hs.2.2.2.1.comp (by fun_prop) (fun x hx => (hmap x hx).2.2.2)
  have hχ0 : χ 0 = 0 := by
    have hp := (hmap 0 ⟨le_rfl,hL.le⟩).2.2.2
    simpa only [χ,add_zero] using (hdev.2.2.2.2.2.2.1 (u,u) (by simpa using hp)).2.mpr rfl
  have hχ' : ∀ x ∈ Icc 0 L, K⁻¹ ≤ derivWithin χ (Icc 0 L) x ∧
      derivWithin χ (Icc 0 L) x ≤ K := by
    intro x hx
    have hline : HasDerivWithinAt (fun x : ℝ => ((u,u+x) : ℝ × ℝ)) (0,1) (Icc 0 L) x := by
      simpa using ((hasDerivAt_const x u).prodMk ((hasDerivAt_const x u).add (hasDerivAt_id x))).hasDerivWithinAt
    have hh := (hs.2.2.2.1.differentiableOn (by norm_num) _ (hmap x hx).2.2.2).hasFDerivWithinAt.comp_hasDerivWithinAt
      x hline (fun x hx => (hmap x hx).2.2.2)
    have he : derivWithin χ (Icc 0 L) x = partialV D r (u,u+x) := hh.derivWithin (uniqueDiffOn_Icc hL x hx)
    rw [he]
    exact ⟨hb.radiusVLower _ (hmap x hx),hb.radiusVUpper _ (hmap x hx)⟩
  have hf := gtCtPersL_jOpen_datum_memY hdev hfill hb hd hNorm hα hM haR hτ hu huτ hτb hba hfin
  have hm := memY_inverse_radius hα hK hL hχ hχ0 hχ' hf
  have hχL : χ L = r (u,b) := by
    dsimp [χ,L]
    congr 1
    ext <;> dsimp
    ring
  rw [hχL] at hm
  refine ⟨_,hm,?_⟩
  intro yI
  let y := yI.1
  have hy := yI.2
  let x := Function.invFunOn χ (Icc 0 L) y
  have hDχ := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
    (show (Icc (0:ℝ) L).Nontrivial from ⟨0,⟨le_rfl,hL.le⟩,L,⟨hL.le,le_rfl⟩,ne_of_lt hL⟩)
    hχ (by norm_num) (fun x hx => (inv_pos.mpr hK).trans_le (hχ' x hx).1)
  have himg : χ '' Icc (0:ℝ) L = Icc 0 (r (u,b)) := by
    simpa only [hχ0,hχL] using hχ.continuousOn.image_Icc_of_monotoneOn hL.le hDχ.strictMonoOn.monotoneOn
  have hyimg : y ∈ χ '' Icc (0:ℝ) L := by rwa [himg]
  have hx := hDχ.mapsTo_inv hyimg
  have hxy := hDχ.rightInvOn hyimg
  have hxI : u+x ∈ Icc u b := ⟨by dsimp [x] at *; linarith [hx.1],by dsimp [L] at hx; linarith [hx.2]⟩
  change φ (u,u+x) = areaRadiusDatumInterval r φ u b hinj himage yI
  exact (areaRadiusDatum_choice_independent hinj _ hxI hxy).symm

end CriticalCollapse.Pers259.Repaired
