module

public import CriticalCollapse.Proofs.BnChainA.NormLimit
public import CriticalCollapse.Proofs.B05274.Geometry
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology Bnc04b Bnc04d Loc4Tame157
open _root_.CriticalCollapse.Inv

/-- Graph node BNC09-Rp-LOC#limit-c3, common-domain restriction
: restricting the original maximum Ck
norm to a smaller domain and a lower derivative order cannot increase it.
All tensors remain the frozen within-domain derivatives. -/
theorem bnc09RpLoc_fieldCkNorm_restrict {D S : Set (ℝ × ℝ)}
    (hc : IsCompact D) (hD : UniqueDiffOn ℝ D) (hS : UniqueDiffOn ℝ S)
    (hsub : S ⊆ D) {j k : ℕ} (hjk : j ≤ k) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ k f D) : fieldCkNorm j S f ≤ fieldCkNorm k D f := by
  apply Real.sSup_le _ (fieldCkNorm_nonneg k D f)
  rintro z ⟨i,hi,d,p,hp,rfl⟩
  change |iteratedFDerivWithin ℝ i f S p (fun l => if d l = 0 then (1,0) else (0,1))| ≤ _
  rw [iteratedFDerivWithin_subset hsub hS hD
    (hf.of_le (by exact_mod_cast hi.trans hjk)) hp]
  exact le_csSup (bddAbove_fieldCkSet hc hD hf) ⟨i,hi.trans hjk,d,p,hsub hp,rfl⟩

/-- Graph node BNC09-Rp-LOC#limit-c3, uniform source slope window
: the norm bound fixes a common smaller
width before epsilon or any approximant. The nearly flat geometry is
then derived from the actual normalized corner jets, rather than added
as an independent geometric or operator-convergence premise. -/
theorem bnc09RpLoc_common_geometry (C H : ℝ) (hC : 0 ≤ C) (hH : 0 < H) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ H ∧ ∀ η : ℝ, 0 < η → η ≤ δ →
      ∀ (c : ℝ) (r : ℝ × ℝ → ℝ),
      ContDiffOn ℝ 4 r (bncQuadrant c H) → r (c,c)=0 →
      partialU (bncQuadrant c H) r (c,c)=-(1/2:ℝ) →
      partialV (bncQuadrant c H) r (c,c)=(1/2:ℝ) →
      fieldCkNorm 4 (bncQuadrant c H) r ≤ C →
      CornerGeometry c η r ((1-(27/1000:ℝ))/2) ((1+(27/1000:ℝ))/2) := by
  obtain ⟨δ,hδ,hδH,hgeom⟩ := B05274.bnc0905_uniform_geometry C H hC hH
  refine ⟨δ,hδ,hδH,?_⟩
  intro η hη hηδ c r hr hz hU hV hb
  apply hgeom η hη hηδ c r (hr.of_le (by norm_num)) hz hU hV
  exact (bnc09RpLoc_fieldCkNorm_restrict (bnc0904_closed_calculus c hH).2
    (bnc0904_closed_calculus c hH).1 (bnc0904_closed_calculus c hH).1
    Subset.rfl (by norm_num : 3 ≤ 4) hr).trans hb

end CriticalCollapse.BnChainA
