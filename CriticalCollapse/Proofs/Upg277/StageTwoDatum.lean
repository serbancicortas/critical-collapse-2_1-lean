module

public import CriticalCollapse.Proofs.Upg277.StageTwoGeometry
public import CriticalCollapse.Proofs.Upg277.StageTwoOldDatum
public import CriticalCollapse.Proofs.Upg277.StageTwoFar
public import CriticalCollapse.Proofs.Upg277.AreaDatum

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull BdBondi CextO2 YClass Rs264

/-- Graph node GT-CT-CEXT#stage2, the complete datum clause
: from the source PERS
hypotheses, an actual extended cone has its canonical area-radius
datum in Y. Relative openness, positive slope, the old
closed endpoint, all far HOL edges, gluing, and the general-c inverse
conversion are proved internally. No stage2 datum premise is added. -/
theorem gtCtCext_stage2_datum {Λ R a eta α K M : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hd : MemY α R d) (hNorm : yNorm α R d ≤ M)
    (hα : 1/2 < α ∧ α < 1) (haR : a < 2*R)
    (ho : (a,a) ∉ D) (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hb : LowerBounds K (centreTriangle 0 a \ {(a,a)}) D Ω r φ)
    (heta : eta ∈ Ioo 0 a) :
    ∃ eps0 : ℝ, 0 < eps0 ∧ a+eps0 < 2*R ∧
      (∀ v ∈ Icc (a-eta) (a+eps0), (a-eta,v) ∈ D ∧
        0 < partialV D r (a-eta,v)) ∧
      MemY α (r (a-eta,a+eps0)) (coneDatum r φ (a-eta) (eta+eps0)) := by
  have hη0 : 0 < eta := heta.1
  have ha : 0 < a := heta.1.trans heta.2
  have hOld := gtCtCext_stage2_oldDatum K M a |Λ| α ha hα
  have hnear := hOld Λ R d D Ω r φ hΛ rfl haR.le hdev hd hNorm ho hfill hb eta heta
  obtain ⟨eps0,heps,hepsR,hQD,hS0⟩ := gtCtCext_stage2_geometry hdev hfill hb haR heta
  have hfar := gtCtCext_stage2_far_of_geometry hΛ hdev hd hNorm hα hepsR.le ho hfill hb heta heps hQD
  have hb' := Pers270.lowerBounds_restrict (show lowerRegion a D ⊆ centreTriangle 0 a \ {(a,a)} from
    fun p hp => ⟨⟨hp.1,hp.2.1,hp.2.2.1⟩,fun he => ho (he ▸ hp.2.2.2)⟩) hb
  have hK : 0 < K := zero_lt_one.trans_le (ctxPersStep0_one_le_K hdev ha.le hb')
  have hpos : 0 < K⁻¹/2 := by positivity
  have hS : ∀ v ∈ Icc (a-eta) (a+eps0), (a-eta,v) ∈ D ∧
      0 < partialV D r (a-eta,v) := fun v hv => ⟨(hS0 v hv).1,hpos.trans (hS0 v hv).2⟩
  have hf : ContDiffOn ℝ 2 (fun x => φ (a-eta,a-eta+x)) (Icc (eta/2) (eta+eps0)) :=
    hdev.2.2.2.2.2.1.2.2.2.2.1.comp (by fun_prop) (fun x hx =>
      (hS (a-eta+x) ⟨by linarith [heta.1,hx.1],by linarith [hx.2]⟩).1)
  have hphysical := Pers259.gtCtPersL_jOpen_memY_glue (by linarith [hα.1] : 0 ≤ α)
    (show 0 < eta/2 by positivity) (show eta/2 < eta by linarith [heta.1])
    (show eta ≤ eta+eps0 by linarith) hnear hf hfar
  have hell : 0 < eta+eps0 := by positivity
  have hend : (a-eta)+(eta+eps0)=a+eps0 := by ring
  have hS' : ∀ v ∈ Icc (a-eta) ((a-eta)+(eta+eps0)), (a-eta,v) ∈ D := by
    rw [hend]
    exact fun v hv => (hS v hv).1
  have hv' : ∀ v ∈ Icc (a-eta) ((a-eta)+(eta+eps0)), 0 < partialV D r (a-eta,v) := by
    rw [hend]
    exact fun v hv => (hS v hv).2
  have harea := coneDatum_memY_of_physical hdev hα hell hS' hv' hphysical
  rw [hend] at harea
  exact ⟨eps0,heps,hepsR,hS,harea⟩

end CriticalCollapse.Upg277
