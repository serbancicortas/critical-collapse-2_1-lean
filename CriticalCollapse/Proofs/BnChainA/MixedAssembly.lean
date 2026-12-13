module

public import CriticalCollapse.Proofs.BnChainA.PastedSolution
public import CriticalCollapse.Proofs.BnChainA.GeometryRestriction
public import CriticalCollapse.Proofs.BnChainC.CornerClass
public import CriticalCollapse.Proofs.Loc4Thm171.Main

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology GtCt14 CentreExt Bnc04b Bnc04d Bnc181 Loc4Thm171 GGGou2

/-- Graph node BNC09-Rp-LOC, final analytic assembly
: the constructed quadrant solution
and its proved seam regularity give a full classical solution on K,
with the unchanged norm bound, every ordered top-jet estimate in the
whole-domain chart, original reference and cone traces, regular centre,
off-centre positivity and uniqueness in the source C2/C1 class.
All comparison-class slice equations and the cone slope are derived.
This implication does not construct the GT-10 approximant family. -/
theorem bnc09RpLoc_assemble_mixed_solution {c η η₀ Λ C : ℝ}
    (hη : 0 < η) (hηη₀ : η ≤ η₀) (hΛ : Λ < 0) {a : ℝ → ℝ}
    {r ω φ rS ωS φS : ℝ × ℝ → ℝ} {rC ωC φC : ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (centreTriangle (c-η₀) (c+η₀))
      (fun p => Real.exp (ωS p)) rS φS)
    (hc : ∀ t ∈ Icc (c-η₀) (c+η₀), rS (t,t)=0 ∧
      partialV (centreTriangle (c-η₀) (c+η₀)) rS (t,t)=1/2 ∧
      ωS (t,t)=0 ∧ φS (t,t)=a t)
    (hposS : ∀ p ∈ centreTriangle (c-η₀) (c+η₀), p.1 < p.2 → 0 < rS p)
    (hq : IsDoubleNullSolution 3 Λ (bncQuadrant c η) (fun p => Real.exp (ω p)) r φ)
    (hlo : ∀ p ∈ bncQuadrant c η, (p.2-p.1)/4 ≤ r p)
    (he : ∀ u ∈ Icc (c-η) c,
      r (u,c)=rS (u,c) ∧ ω (u,c)=ωS (u,c) ∧ φ (u,c)=φS (u,c))
    (hd : ∀ v ∈ Icc c (c+η), r (c,v)=rC v ∧ ω (c,v)=ωC v ∧ φ (c,v)=φC v)
    (hb : Inv.fieldCkNorm 3 (bncQuadrant c η) φ+
      Inv.fieldCkNorm 3 (bncQuadrant c η) ω+Inv.fieldCkNorm 4 (bncQuadrant c η) r ≤ C)
    (hr : ContDiffOn ℝ 4 (fun p => if p.2 ≤ c then rS p else r p)
      (centreTriangle (c-η) c ∪ bncQuadrant c η))
    (hw : ContDiffOn ℝ 3 (fun p => if p.2 ≤ c then ωS p else ω p)
      (centreTriangle (c-η) c ∪ bncQuadrant c η))
    (hp : ContDiffOn ℝ 3 (fun p => if p.2 ≤ c then φS p else φ p)
      (centreTriangle (c-η) c ∪ bncQuadrant c η)) :
    let R := fun p => if p.2 ≤ c then rS p else r p
    let W := fun p => if p.2 ≤ c then ωS p else ω p
    let F := fun p => if p.2 ≤ c then φS p else φ p
    let K := bnc04Domain (c-η) c (c+η)
    IsDoubleNullSolution 3 Λ K (fun p => Real.exp (W p)) R F ∧
    ContDiffOn ℝ 3 W K ∧
    Inv.fieldCkNorm 3 (bncQuadrant c η) F+Inv.fieldCkNorm 3 (bncQuadrant c η) W+
      Inv.fieldCkNorm 4 (bncQuadrant c η) R ≤ C ∧
    (∀ wp ww wr : List Bool, wp.length=3 → ww.length=3 → wr.length=4 →
      ∀ p ∈ bncQuadrant c η, |wordPartial K wp F p|+|wordPartial K ww W p|+
        |wordPartial K wr R p| ≤ C) ∧
    EqOn R rS (centreTriangle (c-η) c) ∧ EqOn W ωS (centreTriangle (c-η) c) ∧
    EqOn F φS (centreTriangle (c-η) c) ∧
    (∀ v ∈ Icc c (c+η), R (c,v)=rC v ∧ W (c,v)=ωC v ∧ F (c,v)=φC v) ∧
    (∀ t ∈ Icc (c-η) c, R (t,t)=0 ∧ partialV K R (t,t)=1/2 ∧
      W (t,t)=0 ∧ F (t,t)=a t) ∧
    (∀ p ∈ K, p.1 < p.2 → 0 < R p) ∧
    ∀ r' ω' φ' : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (centreTriangle (c-η) c) (fun p => Real.exp (ω' p)) r' φ' →
      (∀ p ∈ centreTriangle (c-η) c, p.1 < p.2 → 0 < r' p) →
      (∀ t ∈ Icc (c-η) c, r' (t,t)=0 ∧ partialV (centreTriangle (c-η) c) r' (t,t)=1/2 ∧
        ω' (t,t)=0 ∧ φ' (t,t)=a t) →
      bnc09QuadrantClass Λ c η r' ω' φ' →
      (∀ v ∈ Icc c (c+η), r' (c,v)=rC v ∧ ω' (c,v)=ωC v ∧ φ' (c,v)=φC v) →
      ∀ p ∈ K, r' p=R p ∧ ω' p=W p ∧ φ' p=F p := by
  intro R W F K
  let T := centreTriangle (c-η) c
  let Q := bncQuadrant c η
  have eK : T ∪ Q=K := by
    ext p
    simp only [T,Q,K,centreTriangle,bncQuadrant,bnc04Domain,mem_union,mem_ofPred_eq,mem_prod,mem_Icc]
    constructor
    · rintro (ht | hq')
      · exact ⟨ht.1,ht.2.1.trans ht.2.2,ht.2.1,by linarith [ht.2.2]⟩
      · exact ⟨hq'.1.1,hq'.1.2,hq'.1.2.trans hq'.2.1,hq'.2.2⟩
    · intro h
      by_cases hv : p.2 ≤ c
      · exact Or.inl ⟨h.1,h.2.2.1,hv⟩
      · exact Or.inr ⟨⟨h.1,h.2.1⟩,le_of_lt (lt_of_not_ge hv),h.2.2.2⟩
  obtain ⟨sol,et,eq⟩ := bnc09RpLoc_pasted_solution hη hηη₀ hs hq he hr hw hp
  change IsDoubleNullSolution 3 Λ (T ∪ Q) (fun p => Real.exp (W p)) R F at sol
  change EqOn R rS T ∧ EqOn W ωS T ∧ EqOn F φS T at et
  change EqOn R r Q ∧ EqOn W ω Q ∧ EqOn F φ Q at eq
  change ContDiffOn ℝ 4 R (T ∪ Q) at hr
  change ContDiffOn ℝ 3 W (T ∪ Q) at hw
  change ContDiffOn ℝ 3 F (T ∪ Q) at hp
  rw [eK] at sol hr hw hp
  have tK : T ⊆ K := by rw [← eK]; exact subset_union_left
  have qK : Q ⊆ K := by rw [← eK]; exact subset_union_right
  have tS : T ⊆ centreTriangle (c-η₀) (c+η₀) := by
    intro p hp'
    exact ⟨by linarith [hp'.1],hp'.2.1,by linarith [hp'.2.2]⟩
  have cT : ∀ t ∈ Icc (c-η) c, rS (t,t)=0 ∧ partialV T rS (t,t)=1/2 ∧
      ωS (t,t)=0 ∧ φS (t,t)=a t := by
    intro t ht
    have hp' : (t,t) ∈ T := ⟨ht.1,le_rfl,ht.2⟩
    have ht' : t ∈ Icc (c-η₀) (c+η₀) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    refine ⟨(hc t ht').1,?_,(hc t ht').2.2.1,(hc t ht').2.2.2⟩
    rw [Model2.partialV_subset tS (uniqueDiffOn_centreTriangle (by linarith : c-η<c)) hp'
      (hs.2.2.2.1.differentiableOn (by norm_num) _ (tS hp'))]
    exact (hc t ht').2.1
  have cen := bnc09RpLoc_pasted_centre hη (by rwa [eK]) et cT
  rw [eK] at cen
  have pos : ∀ p ∈ K, p.1 < p.2 → 0 < R p := by
    intro p hp' hlt
    have hpU : p ∈ T ∪ Q := eK ▸ hp'
    rcases hpU with ht | hq'
    · rw [et.1 ht]
      exact hposS p (tS ht) hlt
    · rw [eq.1 hq']
      exact (by linarith : 0 < (p.2-p.1)/4).trans_le (hlo p hq')
  have bound : Inv.fieldCkNorm 3 Q F+Inv.fieldCkNorm 3 Q W+Inv.fieldCkNorm 4 Q R ≤ C := by
    rw [fieldCkNorm_congr eq.2.2,fieldCkNorm_congr eq.2.1,fieldCkNorm_congr eq.1]
    exact hb
  have top : ∀ wp ww wr : List Bool, wp.length=3 → ww.length=3 → wr.length=4 →
      ∀ p ∈ Q, |wordPartial K wp F p|+|wordPartial K ww W p|+|wordPartial K wr R p| ≤ C := by
    intro wp ww wr hwp hww hwr p hp'
    have bn {k : ℕ} {f : ℝ × ℝ → ℝ} (cf : ContDiffOn ℝ k f K) (w : List Bool)
        (hlen : w.length=k) : |wordPartial K w f p| ≤ Inv.fieldCkNorm k Q f := by
      rw [← GtCore148.gt22_words_subset qK (bnc0904_closed_calculus c hη).1 sol.2.1 w
        (cf.of_le (by exact_mod_cast hlen.le)) hp']
      exact B03265.bnc0903_word_le_ckNorm (bnc0904_closed_calculus c hη).2
        (bnc0904_closed_calculus c hη).1 (B05274.bnc0905_closed_calculus c hη).2
        (cf.mono qK) w hlen.le hp'
    exact (add_le_add (add_le_add (bn hp wp hwp) (bn hw ww hww)) (bn hr wr hwr)).trans bound
  have data : ∀ v ∈ Icc c (c+η), R (c,v)=rC v ∧ W (c,v)=ωC v ∧ F (c,v)=φC v := by
    intro v hv
    have hvQ : (c,v) ∈ Q := ⟨⟨by linarith,le_rfl⟩,hv⟩
    exact ⟨(eq.1 hvQ).trans (hd v hv).1,(eq.2.1 hvQ).trans (hd v hv).2.1,
      (eq.2.2 hvQ).trans (hd v hv).2.2⟩
  refine ⟨sol,hw,bound,top,et.1,et.2.1,et.2.2,data,cen,pos,?_⟩
  have solT := Model2.isDoubleNullSolution_mono sol tK
    (uniqueDiffOn_centreTriangle (by linarith : c-η<c))
  have solQ := Model2.isDoubleNullSolution_mono sol qK (bnc0904_closed_calculus c hη).1
  have posQ : ∀ p ∈ Q, p ≠ (c,c) → 0 < R p := by
    intro p hp' hpc
    apply pos p (qK hp')
    by_contra hn
    have heq : p.1=p.2 := le_antisymm (hp'.1.2.trans hp'.2.1) (le_of_not_gt hn)
    exact hpc (Prod.ext (by linarith [hp'.1.2,hp'.2.1]) (by linarith [hp'.1.2,hp'.2.1]))
  have cl := BnChainC.bnc09RpId_quadrant_class hη (GtMisc.gt19_solution_two solQ) posQ
  have cls : bnc09QuadrantClass Λ c η R W F := by simpa only [Real.log_exp] using cl
  have cT' : ∀ t ∈ Icc (c-η) c, R (t,t)=0 ∧ partialV T R (t,t)=1/2 ∧
      W (t,t)=0 ∧ F (t,t)=a t := by
    intro t ht
    have hpt : (t,t) ∈ T := ⟨ht.1,le_rfl,ht.2⟩
    refine ⟨(cen t ht).1,?_,(cen t ht).2.2.1,(cen t ht).2.2.2⟩
    rw [Model2.partialV_subset tK solT.2.1 hpt
      (hr.differentiableOn (by norm_num) _ (tK hpt))]
    exact (cen t ht).2.1
  have cone : HasDerivWithinAt (fun v => R (c,v)) (1/2) (Icc c (c+η)) c := by
    have hpt : (c,c) ∈ Q := ⟨⟨by linarith,le_rfl⟩,le_rfl,by linarith⟩
    have hd' := Calc.hasDerivWithinAt_slice_partialV hpt.1
      (solQ.2.2.2.1.differentiableOn (by norm_num) _ hpt)
    change HasDerivWithinAt (fun v => R (c,v)) (partialV Q R (c,c)) (Icc c (c+η)) c at hd'
    have hv := Model2.partialV_subset qK solQ.2.1 hpt
      (hr.differentiableOn (by norm_num) _ (qK hpt))
    rw [hv,(cen c ⟨by linarith,le_rfl⟩).2.1] at hd'
    exact hd'
  intro r' ω' φ' ht' pos' cen' cq' cd'
  obtain ⟨_,_,_,_,_,_,_,_,last⟩ := bnc09Rp_uniqueness hΛ hη
    (GtMisc.gt19_solution_two solT) ht' (fun p hp' => pos p (tK hp')) pos' cT' cen'
    cls cq' cone (fun v hv => ⟨(data v hv).1.trans (cd' v hv).1.symm,
      (data v hv).2.1.trans (cd' v hv).2.1.symm,(data v hv).2.2.trans (cd' v hv).2.2.symm⟩)
  exact last

end CriticalCollapse.BnChainA
