module

public import CriticalCollapse.Proofs.Upg277.StageTwoEdges
public import CriticalCollapse.Proofs.Upg277.HolCompact
public import CriticalCollapse.Proofs.Pers270.Open
public import CriticalCollapse.Proofs.CextO2.EdgeData
public import CriticalCollapse.Proofs.Pers259.FarDatum

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull BdBondi CextO CextO2 CtxHol ZClass
open scoped ENNReal

/-- Graph node GT-CT-CEXT#stage2, HOL on the actual extended far
rectangle: all bottom and initial edge inputs are
produced from PERS and the original Y datum. The only geometric input
is the rectangle inclusion supplied by stage2_geometry. -/
theorem gtCtCext_stage2_far_top_of_geometry {Λ R a eta eps0 α K M : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hα : 1/2 < α ∧ α < 1) (haR : a+eps0 ≤ 2*R)
    (ho : (a,a) ∉ D) (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hb0 : LowerBounds K (centreTriangle 0 a \ {(a,a)}) D Ω r φ)
    (heta : eta ∈ Ioo 0 a) (heps : 0 < eps0)
    (hQD : Icc 0 (a-eta) ×ˢ Icc (a-eta/2) (a+eps0) ⊆ D) :
    topTwo α (rhoTDomain (Icc 0 (a-eta) ×ˢ Icc (a-eta/2) (a+eps0)))
      (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) < ⊤ := by
  let Q := Icc 0 (a-eta) ×ˢ Icc (a-eta/2) (a+eps0)
  have hη : 0 < eta := heta.1
  have ha : 0 < a := heta.1.trans heta.2
  have hu : 0 < a-eta := by linarith [heta.2]
  have hv : a-eta/2 < a+eps0 := by linarith [heta.1]
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hu).prod (uniqueDiffOn_Icc hv)
  have hs := Model2.isDoubleNullSolution_mono hdev.2.2.2.2.2.1 hQD hQ
  have hedges := gtCtCext_stage2_edges hΛ hdev hd hNorm hα haR ho hfill hb0 heta heps
  have hrpos : ∀ p ∈ Q, 0 < r p := by
    intro p hp
    have hh := hdev.2.2.2.2.2.2.1 p (hQD hp)
    have hpsep : p.1 < p.2 := by linarith [hp.1.2,hp.2.1,heta.1]
    exact lt_of_le_of_ne hh.1 (Ne.symm (fun he => hpsep.ne (hh.2.mp he)))
  have hH := hol_interior_finite hu hv hα hs hrpos hedges
  have hbox : ∀ x ∈ rhoTDomain Q,
      0 ≤ x.1 ∧ x.1 ≤ a+eps0 ∧ 0 ≤ x.2 ∧ x.2 ≤ a+eps0 := by
    intro x hx
    change (0 ≤ x.2-x.1 ∧ x.2-x.1 ≤ a-eta) ∧
      (a-eta/2 ≤ x.2+x.1 ∧ x.2+x.1 ≤ a+eps0) at hx
    have hx1 : 0 ≤ x.1 := by linarith [hx.1.2,hx.2.1,heta.1]
    constructor
    · exact hx1
    constructor
    · linarith [hx.1.1,hx.2.2]
    constructor <;> linarith [hx.1.1,hx.2.1,hx.2.2,heta.2]
  have hdiam : ∀ x ∈ rhoTDomain Q, ∀ y ∈ rhoTDomain Q, zDist x y ≤ 2*(a+eps0) := by
    intro x hx y hy
    have hx' := hbox x hx
    have hy' := hbox y hy
    apply (zDist_le_twice_dist x y).trans
    apply mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact max_le (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have htop : topTwo α (rhoTDomain Q) (pullbackRhoT (fun p => Real.log (Ω p)))
      (pullbackRhoT r) (pullbackRhoT φ) < ⊤ :=
    (topTwo_le_hol (α := α) (Ω := Ω) (r := r) (φ := φ) hdiam (fun x hx => (hbox x hx).2.1)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨ctxHol_levelTwoSup_finite hs,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hH⟩)
  exact htop

/-- Graph node GT-CT-CEXT#stage2, trace restriction: finite top2 on the actual far rectangle gives the outgoing
scalar second-Holder input on the overlapping physical interval. -/
theorem stage2_far_trace_of_top {Λ a eta eps0 α : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (heta : eta ∈ Ioo 0 a) (heps : 0 < eps0) (hα : 1/2 < α ∧ α < 1)
    (hs : IsDoubleNullSolution 2 Λ (Icc 0 (a-eta) ×ˢ Icc (a-eta/2) (a+eps0)) Ω r φ)
    (htop : topTwo α (rhoTDomain (Icc 0 (a-eta) ×ˢ Icc (a-eta/2) (a+eps0)))
      (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) < ⊤) :
    holderSemi1 α (Icc (eta/2) (eta+eps0))
      (iteratedDerivWithin 2 (fun x => φ (a-eta,a-eta+x)) (Icc (eta/2) (eta+eps0))) < ⊤ := by
  let Q := Icc 0 (a-eta) ×ˢ Icc (a-eta/2) (a+eps0)
  let I := Icc ((a-eta)+eta/2) ((a-eta)+(eta+eps0))
  have hη : 0 < eta := heta.1
  have hu : 0 < a-eta := by linarith only [heta.2]
  have hv : a-eta/2 < a+eps0 := by linarith only [hη,heps]
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hu).prod (uniqueDiffOn_Icc hv)
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by linarith only [hη,heps] : (a-eta)+eta/2 < (a-eta)+(eta+eps0))
  have hmap : ∀ v ∈ I, (a-eta,v) ∈ Q := by
    intro v hv'
    exact ⟨⟨hu.le,le_rfl⟩,⟨by linarith only [hv'.1],by linarith only [hv'.2]⟩⟩
  have hρ : ∀ x ∈ rhoTDomain Q, eta/4 ≤ x.1 := by
    intro x hx
    change (0 ≤ x.2-x.1 ∧ x.2-x.1 ≤ a-eta) ∧
      (a-eta/2 ≤ x.2+x.1 ∧ x.2+x.1 ≤ a+eps0) at hx
    linarith only [hx.1.2,hx.2.1]
  have htrace : holderSemi1 α I (iteratedDerivWithin 2 (fun v => φ (a-eta,v)) I) < ⊤ :=
    Pers259.vertical_scalar_holder_of_topTwo (D := Q) (I := I) (u := a-eta) (f := φ) (α := α) (ρ₀ := eta/4)
      (ω := pullbackRhoT (fun p => Real.log (Ω p))) (r := pullbackRhoT r)
      hQ (ctxHol_rectangle_closure_interior hu hv) hI hs.2.2.2.2.1 hmap
      ⟨by linarith only [hα.1],hα.2.le⟩ (show 0 < eta/4 by positivity) hρ htop
  exact Pers259.holderSemi1_iterated_translate (n := 2) (α := α)
    (f := fun v => φ (a-eta,v)) (u := a-eta) (c := eta/2) (L := eta+eps0) htrace

/-- Graph node GT-CT-CEXT#stage2, actual far trace
: the outgoing trace input is produced
from the original source hypotheses and proved rectangle geometry. -/
theorem gtCtCext_stage2_far_of_geometry {Λ R a eta eps0 α K M : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hα : 1/2 < α ∧ α < 1) (haR : a+eps0 ≤ 2*R)
    (ho : (a,a) ∉ D) (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hb0 : LowerBounds K (centreTriangle 0 a \ {(a,a)}) D Ω r φ)
    (heta : eta ∈ Ioo 0 a) (heps : 0 < eps0)
    (hQD : Icc 0 (a-eta) ×ˢ Icc (a-eta/2) (a+eps0) ⊆ D) :
    holderSemi1 α (Icc (eta/2) (eta+eps0))
      (iteratedDerivWithin 2 (fun x => φ (a-eta,a-eta+x)) (Icc (eta/2) (eta+eps0))) < ⊤ := by
  have hu : 0 < a-eta := by linarith only [heta.2]
  have hv : a-eta/2 < a+eps0 := by linarith only [heta.1,heps]
  have hQ := (uniqueDiffOn_Icc hu).prod (uniqueDiffOn_Icc hv)
  have hs := Model2.isDoubleNullSolution_mono hdev.2.2.2.2.2.1 hQD hQ
  have htop := gtCtCext_stage2_far_top_of_geometry hΛ hdev hd hNorm hα haR ho hfill hb0 heta heps hQD
  exact stage2_far_trace_of_top heta heps hα hs htop

end CriticalCollapse.Upg277
