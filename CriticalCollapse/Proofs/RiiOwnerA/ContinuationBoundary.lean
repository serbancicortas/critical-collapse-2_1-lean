module

public import CriticalCollapse.Proofs.RiiOwnerA.ContinuationGeometry
public import CriticalCollapse.Proofs.RiiOwnerA.BootstrapCarrier

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set Metric Geom LocRi191 CentreExt Riixi300

/-- Graph node RII-BC (RII-MAIN-GAPS §6.1–6.3): the natural closed
bootstrap region is exactly the closure of the compact centre triangle minus
its Region I part. Its intersection with the known part is precisely C.
The cutoff is taken strictly above the first C point, as is sufficient for
the relatively open exhaustion. -/
theorem riiBc_cut_natural_boundary {c Λ uIn s : ℝ} (hc : c ≠ 0)
    (hΛ : Λ < 0) (hs : s < 0)
    (hcorner : (uIn,s) ∈ regionII c Λ uIn) (hstrict : vCurve c Λ uIn < s)
    (hcurve : ∀ u ∈ Ico uIn 0, u < vCurve c Λ u) :
    let P := centreTriangle uIn s
    let P₀ := regionI c Λ uIn ∩ {p : ℝ × ℝ | p.2 ≤ s}
    let N := regionIIBootXi c Λ uIn uIn s
    closure (P \ P₀) = N ∧ IsCompact N ∧ N = regionII c Λ uIn ∩ P ∧
      N ∩ P₀ = curveC c Λ uIn ∩ {p : ℝ × ℝ | p.2 ≤ s} := by
  intro P P₀ N
  have huC : uCurve c Λ s < 0 := xi_uCurve_neg_of_neg hc hΛ hs
  have hvC : Continuous (vCurve c Λ) := by
    unfold vCurve
    have ha : 0 ≤ 1 + alphaC c / c ^ 2 := by
      have : 0 ≤ alphaC c := by unfold alphaC; positivity
      positivity
    exact (continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr ha))).neg
  have hNform : N = {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uCurve c Λ s ∧
      vCurve c Λ p.1 ≤ p.2 ∧ p.2 ≤ s} := by
    ext p
    constructor
    · intro hp
      exact ⟨hp.1.1,hp.2.2.1,hp.1.2.2.1,hp.2.2.2⟩
    · intro hp
      exact ⟨⟨hp.1,hp.2.1.trans_lt huC,hp.2.2.1,hp.2.2.2.trans_lt hs⟩,
        hp.1,hp.2.1,hp.2.2.2⟩
  have hNc : IsClosed N := by
    rw [hNform]
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        ((isClosed_le (hvC.comp continuous_fst) continuous_snd).inter
          (isClosed_le continuous_snd continuous_const)))
  have hNP : N ⊆ P := by
    intro p hp
    exact ⟨hp.1.1,(hcurve p.1 ⟨hp.1.1,hp.1.2.1⟩).le.trans hp.1.2.2.1,hp.2.2.2⟩
  have hN : N = regionII c Λ uIn ∩ P := by
    ext p
    constructor
    · exact fun hp => ⟨hp.1,hNP hp⟩
    · intro hp
      have hu := (xi_vCurve_le_iff_le_uCurve hc hΛ hp.1.2.1 hs).1
        (hp.1.2.2.1.trans hp.2.2.2)
      exact ⟨hp.1,hp.2.1,hu,hp.2.2.2⟩
  have hdiff : P \ P₀ ⊆ N := by
    intro p hp
    have hu : p.1 < 0 := hp.1.2.1.trans (hp.1.2.2) |>.trans_lt hs
    have hv : vCurve c Λ p.1 < p.2 := by
      by_contra h
      exact hp.2 ⟨⟨hp.1.1,hu,hp.1.2.1,le_of_not_gt h⟩,hp.1.2.2⟩
    rw [hN]
    exact ⟨⟨hp.1.1,hu,hv.le,hp.1.2.2.trans_lt hs⟩,hp.1⟩
  have hnd : uIn < uCurve c Λ s :=
    (xi_vCurve_lt_iff_lt_uCurve hc hΛ hcorner.2.1 hs).1 hstrict
  have hint : interior N ⊆ P \ P₀ := by
    intro p hp
    have hpN := interior_subset hp
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hp)
    let q : ℝ × ℝ := (p.1,p.2-ε/2)
    have hqB : q ∈ Metric.ball p ε := by
      rw [Metric.mem_ball,Prod.dist_eq]
      dsimp only [q]
      rw [dist_self,Real.dist_eq]
      have hab : |p.2-ε/2-p.2| = ε/2 := by
        rw [show p.2-ε/2-p.2 = -(ε/2) by ring,abs_neg,abs_of_pos (by positivity)]
      rw [hab,max_eq_right (by positivity)]
      linarith
    have hqN : q ∈ N := interior_subset (hball hqB)
    have hlt : vCurve c Λ p.1 < p.2 := by
      have hh : vCurve c Λ p.1 ≤ p.2-ε/2 := hqN.1.2.2.1
      linarith
    refine ⟨hNP hpN,?_⟩
    intro hp0
    exact (not_le_of_gt hlt) hp0.1.2.2.2
  have hcl : closure (P \ P₀) = N := by
    apply le_antisymm
    · exact closure_minimal hdiff hNc
    · exact ((regionIIBootXi_calculus hc hΛ hcorner hnd).2).trans (closure_mono hint)
  have hcompact : IsCompact N := ((riiBc_cut_compact uIn s).1).of_isClosed_subset hNc hNP
  refine ⟨hcl,hcompact,hN,?_⟩
  ext p
  constructor
  · intro hp
    have he : p.2 = vCurve c Λ p.1 := le_antisymm hp.2.1.2.2.2 hp.1.1.2.2.1
    exact ⟨Riid288.mem_curveC_iff_vCurve.mpr ⟨⟨hp.1.1.1,hp.1.1.2.1⟩,he⟩,hp.2.2⟩
  · intro hp
    have he := Riid288.mem_curveC_iff_vCurve.mp hp.1
    have hpR : p ∈ regionII c Λ uIn := ⟨he.1.1,he.1.2,he.2.ge,hp.2.trans_lt hs⟩
    refine ⟨?_,⟨he.1.1,he.1.2,(hcurve p.1 he.1).le.trans he.2.ge,he.2.le⟩,hp.2⟩
    rw [hN]
    exact ⟨hpR,he.1.1,(hcurve p.1 he.1).le.trans he.2.ge,hp.2⟩

/-- Graph node RII-BC (RII-MAIN-GAPS §6.3): intersecting a backward
past bootstrap set with the natural Region II part preserves every literal
source bootstrap region used by the quantitative improvements. -/
theorem riiBc_natural_source_past {c Λ uIn s t η : ℝ} (hη : 0 ≤ η)
    (hst : s ≤ t)
    (hcurve : ∀ u ∈ Ico uIn 0, u < vCurve c Λ u)
    {G : Set (ℝ × ℝ)} (hG : IsBPast (kM uIn t (t+η)) G)
    (hGP : G ⊆ centreTriangle uIn s) :
    ∀ p ∈ G ∩ regionII c Λ uIn,
      regionIIBootXi c Λ uIn p.1 p.2 ⊆ G ∩ regionII c Λ uIn := by
  intro p hp q hq
  have hqP : q ∈ centreTriangle uIn s :=
    ⟨hq.1.1,(hcurve q.1 ⟨hq.1.1,hq.1.2.1⟩).le.trans hq.1.2.2.1,
      hq.2.2.2.trans (hGP hp.1).2.2⟩
  have hqK : q ∈ kM uIn t (t+η) :=
    ⟨hqP.1,hqP.2.1.trans (hqP.2.2.trans hst),hqP.2.1,
      (hqP.2.2.trans hst).trans (le_add_of_nonneg_right hη)⟩
  exact ⟨hG.2 p hp.1 q hqK ⟨hq.2.1,hq.2.2.2⟩,hq.1⟩

end CriticalCollapse.RiiOwnerA
