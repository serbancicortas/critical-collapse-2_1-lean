module

public import CriticalCollapse.Proofs.Prio9.UniformMarchBounds
public import CriticalCollapse.Proofs.BnChainA.MarchingConstruction
public import CriticalCollapse.Proofs.BnChainA.MarchingCone

@[expose] public section
namespace CriticalCollapse.Prio9
open Set B03265 BnChainA Bnc04b GGGou2 CentreExt SmallSet2.Unique

/-- Graph node BN-07, uniform reference controls: ALL constants and widths
are chosen before the coordinate, datum and reference fields.
Analytic construction for general-reference approximant construction. An arbitrary normalized reference and near-reference cone data
produce an actual C3 solution by the finite GT-10 march. All partial-field
bounds, strip extensions and overlaps are derived internally. This analytic
helper has no logarithmic-family or order-five mismatch premise. -/
theorem bn07_uniformMarching {Λ η0 KC KL : ℝ}
    (hΛ : Λ < 0) (hη0 : 0 < η0) (hKC : 0 ≤ KC)
    (hKL : 0 ≤ KL) :
    ∃ C : ℝ, 0 < C ∧ ∃ η2 : ℝ, 0 < η2 ∧
      η2 ≤ η0 ∧
    ∀ (c : ℝ) (rS ωS φS : ℝ × ℝ → ℝ)
    (_hS : IsDoubleNullSolution 3 Λ (centreTriangle (c-η0) (c+η0))
      (fun p => Real.exp (ωS p)) rS φS)
    (_hz : rS (c,c)=0)
    (_hu : partialU (centreTriangle (c-η0) (c+η0)) rS (c,c)=-(1/2:ℝ))
    (_hv : partialV (centreTriangle (c-η0) (c+η0)) rS (c,c)=(1/2:ℝ))
    (_hrS : ∀ p ∈ centreTriangle (c-η0) (c+η0), (p.2-p.1)/4 ≤ rS p)
    (_n2 : Inv.fieldCkNorm 2 (centreTriangle (c-η0) (c+η0)) φS +
      Inv.fieldCkNorm 2 (centreTriangle (c-η0) (c+η0)) ωS ≤ KL),
    ∀ H : ℝ, 0 < H → H ≤ η2/2 → 
    ∀ ρ : ℝ, 0 < ρ → ρ < H →
      ∀ rC ωC φC : ℝ → ℝ,
      ContDiffOn ℝ 4 rC (Icc 0 H) → ContDiffOn ℝ 3 ωC (Icc 0 H) →
      ContDiffOn ℝ 3 φC (Icc 0 H) →
      (∀ y ∈ Icc 0 ρ, rC y=rS (c,c+y) ∧
        ωC y=ωS (c,c+y) ∧ φC y=φS (c,c+y)) →
      YClass.ckNorm 3 H φC+YClass.ckNorm 3 H ωC+YClass.ckNorm 4 H rC ≤ KC+1 →
      (∀ y ∈ Icc 0 H, 1/4 ≤ derivWithin rC (Icc 0 H) y) →
      (∀ y ∈ Icc 0 H, derivWithin ωC (Icc 0 H) y*derivWithin rC (Icc 0 H) y =
        derivWithin (derivWithin rC (Icc 0 H)) (Icc 0 H) y+
          rC y*(derivWithin φC (Icc 0 H) y*derivWithin φC (Icc 0 H) y)) →
      ∃ X : ℝ × ℝ → ℝ × ℝ × ℝ,
        IsDoubleNullSolution 3 Λ (bncQuadrant c H)
          (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2) ∧
        (∀ p ∈ Icc (c-H) c ×ˢ Icc c (c+ρ),
          (X p).1=rS p ∧ (X p).2.1=ωS p ∧
          (X p).2.2=φS p) ∧
        (∀ y ∈ Icc 0 H, (X (c,c+y)).1=rC y ∧
          (X (c,c+y)).2.1=ωC y ∧ (X (c,c+y)).2.2=φC y) ∧
        Inv.fieldCkNorm 2 (bncQuadrant c H) (fun p => (X p).2.2)+
          Inv.fieldCkNorm 2 (bncQuadrant c H) (fun p => (X p).2.1)+
          Inv.fieldCkNorm 3 (bncQuadrant c H) (fun p => (X p).1) ≤ C ∧
        (∀ p ∈ bncQuadrant c H, (p.2-p.1)/4 ≤ (X p).1) := by
  obtain ⟨C,hC,η2,hη2,hη20,hEst⟩ := bn07_uniformMarchBounds hΛ hη0 hKC hKL
  refine ⟨C,hC,η2,hη2,hη20,?_⟩
  intro c rS ωS φS hS hz hu hv hrS n2 H hH hH2 ρ hρ hρH rC ωC φC cr cw cp hnear hn hslope hray
  let T := centreTriangle (c-η0) (c+η0)
  let S' := fun p => (rS p,ωS p,φS p)
  let XL := fun v => (rC (v-c),ωC (v-c),φC (v-c))
  have hHη : H ≤ η0 := by linarith
  let KL := Inv.fieldCkNorm 2 T φS + Inv.fieldCkNorm 2 T ωS + Inv.fieldCkNorm 3 T rS
  have hnS : Inv.fieldCkNorm 2 T φS + Inv.fieldCkNorm 2 T ωS + Inv.fieldCkNorm 3 T rS ≤ KL := le_rfl
  have hη : 0 < η0 := hH.trans_le hHη
  have r0 : rC 0=0 := by
    have hz := (hnear 0 ⟨le_rfl,hρ.le⟩).1
    simp only [add_zero] at hz
    exact hz.trans ‹rS (c,c)=0›
  obtain ⟨hXL,hrXL,hXLr,hRay,hXLnorm⟩ := bnc09RpLoc_march_cone hρ hρH cr cw cp r0 hn hslope hray
  have hST : Icc (c-H) c ×ˢ Icc c (c+ρ) ⊆ T := by
    intro p hp
    exact ⟨by linarith [hp.1.1],hp.1.2.trans hp.2.1,by linarith [hp.2.2]⟩
  have near : ∀ v ∈ Icc c (c+ρ), S' (c,v)=XL v := by
    intro v hv
    have he := hnear (v-c) ⟨by linarith [hv.1],by linarith [hv.2]⟩
    simp only [add_sub_cancel] at he
    exact Prod.ext he.1.symm (Prod.ext he.2.1.symm he.2.2.symm)
  have KLpos : 0 ≤ KL := add_nonneg
    (add_nonneg (Inv.fieldCkNorm_nonneg _ _ _) (Inv.fieldCkNorm_nonneg _ _ _))
    (Inv.fieldCkNorm_nonneg _ _ _)
  obtain ⟨X,hX,hb,he,hnX,hrX⟩ := bnc09RpLoc_marching_construction (T := T) (S := S') (XL := XL) hρ hρH hC.le KLpos hKC
    (LocPos.isCompact_centreTriangle _ _) hS.2.1
    (fun p hp => mem_closure_interior_centreTriangle (by linarith) hp)
    hS hST hnS hrS near hXL hrXL hXLr hRay hXLnorm
    (by
      intro x hx hxH X hX hb he
      have ht : ∀ y ∈ Icc 0 H, X (c,c+y)=(rC y,ωC y,φC y) := by
        intro y hy
        simpa only [XL,add_sub_cancel_left] using
          he (c+y) ⟨by linarith [hy.1],by linarith [hy.2]⟩
      have er : EqOn (fun y => (X (c,c+y)).1) rC (Icc 0 H) :=
        fun y hy => congrArg Prod.fst (ht y hy)
      have ew : EqOn (fun y => (X (c,c+y)).2.1) ωC (Icc 0 H) :=
        fun y hy => congrArg (fun z => z.2.1) (ht y hy)
      have ep : EqOn (fun y => (X (c,c+y)).2.2) φC (Icc 0 H) :=
        fun y hy => congrArg (fun z => z.2.2) (ht y hy)
      have norm : YClass.ckNorm 3 H (fun y => (X (c,c+y)).2.2)+
          YClass.ckNorm 3 H (fun y => (X (c,c+y)).2.1)+
          YClass.ckNorm 4 H (fun y => (X (c,c+y)).1) ≤ KC+1 := by
        rw [Bnc293.bnc09RpLoc_ckNorm_congr er,Bnc293.bnc09RpLoc_ckNorm_congr ew,
          Bnc293.bnc09RpLoc_ckNorm_congr ep]
        exact hn
      have low := hEst c rS ωS φS hS hz hu hv hrS n2 H hH hH2 ρ x hρ hρH.le hx hxH X hX
        (fun p hp => ⟨congrArg Prod.fst (hb hp),congrArg (fun z => z.2.1) (hb hp),
          congrArg (fun z => z.2.2) (hb hp)⟩) norm
      exact ⟨low.1,low.2.2.2.2⟩)
  refine ⟨X,hX,?_,?_,hnX,hrX⟩
  · intro p hp
    exact ⟨congrArg Prod.fst (hb hp),congrArg (fun t => t.2.1) (hb hp),
      congrArg (fun t => t.2.2) (hb hp)⟩
  · intro y hy
    have ht := he (c+y) ⟨by linarith [hy.1],by linarith [hy.2]⟩
    simp only [XL,add_sub_cancel_left] at ht
    exact ⟨congrArg Prod.fst ht,congrArg (fun t => t.2.1) ht,congrArg (fun t => t.2.2) ht⟩

end CriticalCollapse.Prio9
