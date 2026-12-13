module

public import CriticalCollapse.Proofs.Upg277.StageTwo
public import CriticalCollapse.Proofs.Rs264.Glue
public import CriticalCollapse.Proofs.C3Gauge.Restrictions

@[expose] public section
namespace CriticalCollapse.Cext280
open Set CentreExt DoubleNull BdBondi Rs264

/-- Graph node GT-CT-CEXT: under precisely the PERS hypotheses with
0<a<2R, a classical C2 development has a strict development extension
containing the missing centre point and agreeing with all three old
fields on D. Stage2 incorporates stage1 with its uniform centre cap;
the landed restart gluing supplies relative openness and pastness. -/
theorem gtCtCext_extension {Λ R α a K : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α ∧ α < 1)
    (ha : 0 < a) (haR : a < 2*R)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hd : YClass.MemY α R d)
    (ho : (a,a) ∉ D) (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hb : LowerBounds K (centreTriangle 0 a \ {(a,a)}) D Ω r φ) :
    ∃ (D' : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
      IsDevelopment 2 Λ R d D' Ω' r' φ' ∧ D ⊂ D' ∧ (a,a) ∈ D' ∧
      EqOn Ω' Ω D ∧ EqOn r' r D ∧ EqOn φ' φ D := by
  obtain ⟨A,_,hstage⟩ :=
    Upg277.gtCtCext_stage2 K (YClass.yNorm α R d) a |Λ| α ha hα
  obtain ⟨eta,heta,_,_,eps0,_,_,_,eps,heps,Ωn,rn,φn,hs,hc,heq⟩ :=
    hstage Λ R d D Ω r φ hΛ rfl haR hdev hd le_rfl ho hfill hb
  obtain ⟨eps1,heps1,_,_,hS⟩ :=
    Upg277.gtCtCext_stage2_geometry hdev hfill hb haR heta
  let e := min eps eps1 / 2
  have he : 0 < e := div_pos (lt_min heps.1 heps1) (by norm_num)
  have heeps : e ≤ eps := by
    have hh := min_le_left eps eps1
    dsimp [e]
    linarith [heps.1]
  have heeps1 : e ≤ eps1 := by
    have hh := min_le_right eps eps1
    dsimp [e]
    linarith
  have hsub : centreTriangle (a-eta) (a+e) ⊆
      centreTriangle (a-eta) (a+eps) := by
    intro p hp
    exact ⟨hp.1,hp.2.1,by linarith [hp.2.2]⟩
  have hQ : UniqueDiffOn ℝ (centreTriangle (a-eta) (a+e)) :=
    uniqueDiffOn_centreTriangle (by linarith [heta.1])
  have hs' := Model2.isDoubleNullSolution_mono hs hsub hQ
  have hc' := C3Gauge.loc4Gauge_regularCentre_restrict hs hc hsub hQ
  have hseg : ∀ v ∈ Icc (a-eta) ((a-eta)+(eta+eps1)), (a-eta,v) ∈ D := by
    intro v hv
    exact (hS v ⟨hv.1,by linarith [hv.2]⟩).1
  obtain ⟨Ωg,rg,φg,hg,eΩ,er,eφ,_,_,_⟩ := gtCtRs_glue hdev hseg
    (show 0 ≤ eta+eps1 by linarith [heta.1])
    (show a-eta < a+e by linarith [heta.1])
    (show a+e ≤ (a-eta)+(eta+eps1) by linarith)
    hs' hc' (fun p hp => heq p ⟨hp.1,hsub hp.2⟩)
  have hDE : D ⊆ restartDomain D R (a-eta) (a+e) := subset_union_left
  have hp : (a,a) ∈ restartDomain D R (a-eta) (a+e) := by
    exact Or.inr ⟨⟨ha.le,le_rfl,haR.le⟩,by linarith [heta.1],by linarith⟩
  refine ⟨restartDomain D R (a-eta) (a+e),Ωg,rg,φg,hg,?_,hp,eΩ,er,eφ⟩
  exact lt_of_le_of_ne hDE (fun heqD => ho (heqD ▸ hp))

end CriticalCollapse.Cext280
