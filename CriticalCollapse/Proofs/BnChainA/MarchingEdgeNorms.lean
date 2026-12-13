module

public import CriticalCollapse.Proofs.BnChainA.GeometryRestriction
public import CriticalCollapse.Proofs.B03265.CornerJetProfile

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set GGGou2 B03265

/-- Graph node BNC09-Rp-LOC#marching, actual edge norm substitution
. The literal source sum of field norms bounds
both the value and the within-edge derivative of the characteristic
triple. No independent derivative witness or edge estimate is assumed. -/
theorem bnc09RpLoc_edge_norms {S : Set (ℝ × ℝ)}
    (hc : IsCompact S) (hu : UniqueDiffOn ℝ S) (hcl : S ⊆ closure (interior S))
    {X : ℝ × ℝ → ℝ × ℝ × ℝ}
    (cr : ContDiffOn ℝ 3 (fun p => (X p).1) S)
    (cw : ContDiffOn ℝ 2 (fun p => (X p).2.1) S)
    (cp : ContDiffOn ℝ 2 (fun p => (X p).2.2) S)
    {B lo hi t : ℝ} (hlo : lo < hi)
    (hn : Inv.fieldCkNorm 2 S (fun p => (X p).2.2)+
      Inv.fieldCkNorm 2 S (fun p => (X p).2.1)+
      Inv.fieldCkNorm 3 S (fun p => (X p).1) ≤ B) :
    (MapsTo (fun z => (z,t)) (Icc lo hi) S →
      ∀ z ∈ Icc lo hi, ‖X (z,t)‖ ≤ B ∧
        ‖derivWithin (fun y => X (y,t)) (Icc lo hi) z‖ ≤ B) ∧
    (MapsTo (fun z => (t,z)) (Icc lo hi) S →
      ∀ z ∈ Icc lo hi, ‖X (t,z)‖ ≤ B ∧
        ‖derivWithin (fun y => X (t,y)) (Icc lo hi) z‖ ≤ B) := by
  have nr := Inv.fieldCkNorm_nonneg 3 S (fun p => (X p).1)
  have nw := Inv.fieldCkNorm_nonneg 2 S (fun p => (X p).2.1)
  have np := Inv.fieldCkNorm_nonneg 2 S (fun p => (X p).2.2)
  have hB : 0 ≤ B := by linarith
  have bounds (p : ℝ × ℝ) (hp : p ∈ S) (w : List Bool) (hw : w.length ≤ 1) :
      |wordPartial S w (fun p => (X p).1) p| ≤ B ∧
      |wordPartial S w (fun p => (X p).2.1) p| ≤ B ∧
      |wordPartial S w (fun p => (X p).2.2) p| ≤ B := by
    have br := bnc0903_word_le_ckNorm (n := 3) hc hu hcl cr w (by omega) hp
    have bw := bnc0903_word_le_ckNorm (n := 2) hc hu hcl cw w (by omega) hp
    have bp := bnc0903_word_le_ckNorm (n := 2) hc hu hcl cp w (by omega) hp
    exact ⟨by linarith,by linarith,by linarith⟩
  have triple (r w f : ℝ) (h : |r| ≤ B ∧ |w| ≤ B ∧ |f| ≤ B) :
      ‖(r,w,f)‖ ≤ B := by
    simpa only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] using h
  have val (p : ℝ × ℝ) (hp : p ∈ S) : ‖X p‖ ≤ B := by
    simpa only [wordPartial,Prod.eta] using triple _ _ _ (bounds p hp [] (by decide))
  constructor
  · intro hm z hz
    have hd {f : ℝ × ℝ → ℝ} (cf : DifferentiableOn ℝ f S) :
        HasDerivWithinAt (fun y => f (y,t)) (partialU S f (z,t)) (Icc lo hi) z :=
      (cf _ (hm hz)).hasFDerivWithinAt.comp_hasDerivWithinAt z
        ((hasDerivWithinAt_id z (Icc lo hi)).prodMk (hasDerivWithinAt_const z (Icc lo hi) t)) hm
    have hr := hd (cr.differentiableOn (by norm_num))
    have hw := hd (cw.differentiableOn (by norm_num))
    have hp := hd (cp.differentiableOn (by norm_num))
    have he := (hr.prodMk (hw.prodMk hp)).derivWithin (uniqueDiffOn_Icc hlo z hz)
    simp only [Prod.eta] at he
    refine ⟨val _ (hm hz),?_⟩
    rw [he]
    exact triple _ _ _ (bounds _ (hm hz) [true] (by decide))
  · intro hm z hz
    have hd {f : ℝ × ℝ → ℝ} (cf : DifferentiableOn ℝ f S) :
        HasDerivWithinAt (fun y => f (t,y)) (partialV S f (t,z)) (Icc lo hi) z :=
      (cf _ (hm hz)).hasFDerivWithinAt.comp_hasDerivWithinAt z
        ((hasDerivWithinAt_const z (Icc lo hi) t).prodMk (hasDerivWithinAt_id z (Icc lo hi))) hm
    have hr := hd (cr.differentiableOn (by norm_num))
    have hw := hd (cw.differentiableOn (by norm_num))
    have hp := hd (cp.differentiableOn (by norm_num))
    have he := (hr.prodMk (hw.prodMk hp)).derivWithin (uniqueDiffOn_Icc hlo z hz)
    simp only [Prod.eta] at he
    refine ⟨val _ (hm hz),?_⟩
    rw [he]
    exact triple _ _ _ (bounds _ (hm hz) [false] (by decide))

end CriticalCollapse.BnChainA
