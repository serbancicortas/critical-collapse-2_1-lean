module

public import CriticalCollapse.Proofs.BnChainA.SeamLimit
public import CriticalCollapse.Proofs.B0ChainA.SolutionPasting
public import CriticalCollapse.Proofs.Bnc181.RpLoc

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology GtCt14 CentreExt Bnc04b Bnc04d Bnc181 SmallSet2.Unique

/-- Graph node BNC09-Rp-LOC#limit-c3 and BNC09-Rp-LOC, actual solution
pasting. Classical seam regularity and the two actual
regional solutions imply all five frozen equations on their whole union.
The fields equal the original reference and quadrant fields on the
respective closed pieces, including both endpoints of the seam. -/
theorem bnc09RpLoc_pasted_solution {c η η₀ Λ : ℝ}
    (hη : 0 < η) (hηη₀ : η ≤ η₀)
    {r ω φ rS ωS φS : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (centreTriangle (c-η₀) (c+η₀))
      (fun p => Real.exp (ωS p)) rS φS)
    (hq : IsDoubleNullSolution 3 Λ (bncQuadrant c η)
      (fun p => Real.exp (ω p)) r φ)
    (he : ∀ u ∈ Icc (c-η) c,
      r (u,c)=rS (u,c) ∧ ω (u,c)=ωS (u,c) ∧ φ (u,c)=φS (u,c))
    (hr : ContDiffOn ℝ 4 (fun p => if p.2 ≤ c then rS p else r p)
      (centreTriangle (c-η) c ∪ bncQuadrant c η))
    (hw : ContDiffOn ℝ 3 (fun p => if p.2 ≤ c then ωS p else ω p)
      (centreTriangle (c-η) c ∪ bncQuadrant c η))
    (hp : ContDiffOn ℝ 3 (fun p => if p.2 ≤ c then φS p else φ p)
      (centreTriangle (c-η) c ∪ bncQuadrant c η)) :
    let R := fun p => if p.2 ≤ c then rS p else r p
    let W := fun p => if p.2 ≤ c then ωS p else ω p
    let F := fun p => if p.2 ≤ c then φS p else φ p
    IsDoubleNullSolution 3 Λ (centreTriangle (c-η) c ∪ bncQuadrant c η)
      (fun p => Real.exp (W p)) R F ∧
    (EqOn R rS (centreTriangle (c-η) c) ∧ EqOn W ωS (centreTriangle (c-η) c) ∧
      EqOn F φS (centreTriangle (c-η) c)) ∧
    (EqOn R r (bncQuadrant c η) ∧ EqOn W ω (bncQuadrant c η) ∧
      EqOn F φ (bncQuadrant c η)) := by
  intro R W F
  have sub : centreTriangle (c-η) c ⊆ centreTriangle (c-η₀) (c+η₀) := by
    intro p hp'
    exact ⟨by linarith [hp'.1],hp'.2.1,by linarith [hp'.2.2]⟩
  have ht := Model2.isDoubleNullSolution_mono hs sub
    (uniqueDiffOn_centreTriangle (by linarith : c-η<c))
  have et : EqOn R rS (centreTriangle (c-η) c) ∧ EqOn W ωS (centreTriangle (c-η) c) ∧
      EqOn F φS (centreTriangle (c-η) c) := by
    exact ⟨fun p hp' => ite_eq_left hp'.2.2,fun p hp' => ite_eq_left hp'.2.2,
      fun p hp' => ite_eq_left hp'.2.2⟩
  have eq : EqOn R r (bncQuadrant c η) ∧ EqOn W ω (bncQuadrant c η) ∧
      EqOn F φ (bncQuadrant c η) := by
    have agree {f g : ℝ × ℝ → ℝ} (he : ∀ u ∈ Icc (c-η) c, f (u,c)=g (u,c)) :
        EqOn (fun p => if p.2 ≤ c then g p else f p) f (bncQuadrant c η) := by
      intro p hp'
      change (if p.2 ≤ c then g p else f p)=f p
      by_cases hv : p.2 ≤ c
      · have hc : p.2=c := le_antisymm hv hp'.2.1
        rw [ite_eq_left hv]
        have hh := he p.1 hp'.1
        have hp : p=(p.1,c) := by ext <;> simp [hc]
        rw [hp]
        exact hh.symm
      · exact ite_eq_right hv
    exact ⟨agree (fun u hu => (he u hu).1),agree (fun u hu => (he u hu).2.1),
      agree (fun u hu => (he u hu).2.2)⟩
  refine ⟨?_,et,eq⟩
  exact B0ChainA.glue_solution_of_field_agreement ht hq
    ⟨fun p hp' => congrArg Real.exp (et.2.1 hp'),et.1,et.2.2⟩
    ⟨fun p hp' => congrArg Real.exp (eq.2.1 hp'),eq.1,eq.2.2⟩ hw.exp hr hp

/-- Graph node BNC09-Rp-LOC, centre normalization after pasting
. The within-union outgoing centre slope
is derived from classical regularity and the actual triangle data.
No matching derivative or regular-centre condition on the union is
assumed. -/
theorem bnc09RpLoc_pasted_centre {c η : ℝ} (hη : 0 < η)
    {a : ℝ → ℝ} {R W F rS ωS φS : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 4 R (centreTriangle (c-η) c ∪ bncQuadrant c η))
    (he : EqOn R rS (centreTriangle (c-η) c) ∧ EqOn W ωS (centreTriangle (c-η) c) ∧
      EqOn F φS (centreTriangle (c-η) c))
    (hc : ∀ t ∈ Icc (c-η) c, rS (t,t)=0 ∧
      partialV (centreTriangle (c-η) c) rS (t,t)=1/2 ∧ ωS (t,t)=0 ∧ φS (t,t)=a t) :
    ∀ t ∈ Icc (c-η) c, R (t,t)=0 ∧
      partialV (centreTriangle (c-η) c ∪ bncQuadrant c η) R (t,t)=1/2 ∧
      W (t,t)=0 ∧ F (t,t)=a t := by
  intro t ht
  have hp : (t,t) ∈ centreTriangle (c-η) c := ⟨ht.1,le_rfl,ht.2⟩
  have hv := Model2.partialV_subset (D := centreTriangle (c-η) c ∪ bncQuadrant c η)
    subset_union_left (uniqueDiffOn_centreTriangle (by linarith : c-η<c)) hp
    (hr.differentiableOn (by norm_num) (t,t) (Or.inl hp))
  have hh := DoubleNull.partialV_congr he.1 hp
  exact ⟨(he.1 hp).trans (hc t ht).1,
    hv.symm.trans (hh.trans (hc t ht).2.1),(he.2.1 hp).trans (hc t ht).2.2.1,
    (he.2.2 hp).trans (hc t ht).2.2.2⟩

end CriticalCollapse.BnChainA
