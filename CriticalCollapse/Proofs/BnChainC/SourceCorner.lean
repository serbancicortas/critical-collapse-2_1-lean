module

public import CriticalCollapse.Proofs.BnChainC.SourceStrip
public import CriticalCollapse.Proofs.BnChainC.CornerClass
public import CriticalCollapse.Proofs.Cext206.MixedGeometry
public import CriticalCollapse.Proofs.GarfProv.Bridge

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set Bnc181 CentreExt Gcc258 GGGou2

/-- Graph node BNC09-Rp-ID: project the
actual comparison solution, normalized centre and full outgoing data
from the complete BN-05 conclusion, then apply the full R-prime-LOC
uniqueness export. The quadrant comparison class is derived from the
frozen equations. All centre/cone and class inputs of the earlier
identification helper are discharged. -/
theorem bnc09RpId_of_bn05
    {q Λ uIn ε εStar κ₁ c η C : ℝ}
    {X : ℝ → ℝ} {Dv cone initialXi initialV : ℝ → Set (ℝ × ℝ)}
    {Ω r φ Ωv rv φv Ωd rd φd : ℝ → ℝ × ℝ → ℝ}
    {rX ωX φX rS ωS φS : ℝ × ℝ → ℝ}
    (hε : ε ∈ Ioo (0:ℝ) εStar) (hc : c=Elem.uEps ε)
    (hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εStar,
      IsDoubleNullSolution 3 Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ (Dv ε) (Ωv ε) (rv ε) (φv ε) ∧
      (∀ p ∈ cone ε, Ω ε p=Ωd ε p ∧ r ε p=rd ε p ∧ φ ε p=φd ε p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε) ∩ centerLine,
        r ε p=0 ∧ Ω ε p=1 ∧
        partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p=1/2 ∧
        hawkingMass Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) p=0 ∧
        φ ε p=(1-ε)*(-q*Real.log (-p.1))) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε),
        0 < partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε), p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV (Dv ε) (rv ε) p)) 
    (hBnc09RpLoc : 0 < η ∧
      IsDoubleNullSolution 3 Λ (bnc04Domain (c-η) c (c+η))
        (fun p => Real.exp (ωX p)) rX φX ∧
      ContDiffOn ℝ 3 ωX (bnc04Domain (c-η) c (c+η)) ∧
      (∀ wp ww wr : List Bool, wp.length=3 → ww.length=3 → wr.length=4 →
        ∀ p ∈ bnc09Quadrant c η,
          |wordPartial (bnc04Domain (c-η) c (c+η)) wp φX p| +
          |wordPartial (bnc04Domain (c-η) c (c+η)) ww ωX p| +
          |wordPartial (bnc04Domain (c-η) c (c+η)) wr rX p| ≤ C) ∧
      EqOn rX rS (centreTriangle (c-η) c) ∧
      EqOn ωX ωS (centreTriangle (c-η) c) ∧
      EqOn φX φS (centreTriangle (c-η) c) ∧
      (∀ v ∈ Icc c (c+η), rX (c,v)=rd ε (c,v) ∧
        ωX (c,v)=Real.log (Ωd ε (c,v)) ∧ φX (c,v)=φd ε (c,v)) ∧
      ∀ r' ω' φ' : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ (centreTriangle (c-η) c)
          (fun p => Real.exp (ω' p)) r' φ' →
        (∀ p ∈ centreTriangle (c-η) c, p.1 < p.2 → 0 < r' p) →
        (∀ t ∈ Icc (c-η) c, r' (t,t)=0 ∧
          partialV (centreTriangle (c-η) c) r' (t,t)=1/2 ∧
          ω' (t,t)=0 ∧ φ' (t,t)=bncCentreDatum q ε t) →
        bnc09QuadrantClass Λ c η r' ω' φ' →
        (∀ v ∈ Icc c (c+η), r' (c,v)=rd ε (c,v) ∧
          ω' (c,v)=Real.log (Ωd ε (c,v)) ∧ φ' (c,v)=φd ε (c,v)) →
        ∀ p ∈ bnc04Domain (c-η) c (c+η),
          r' p=rX p ∧ ω' p=ωX p ∧ φ' p=φX p)
    (hleft : uIn ≤ c-η) (hright : c+η ≤ X ε)
    (hConeDomain : ∀ v ∈ Icc c (c+η), (c,v) ∈ cone ε) :
    EqOn (r ε) rX (bnc04Domain (c-η) c (c+η)) ∧
      EqOn (fun p => Real.log (Ω ε p)) ωX (bnc04Domain (c-η) c (c+η)) ∧
      EqOn (φ ε) φX (bnc04Domain (c-η) c (c+η)) := by
  obtain ⟨c₀,hc₀,hB⟩ := hBn05
  obtain ⟨hs,_,hcone,hcentre,_,hpositive,_,_⟩ := hB ε hε
  rw [← hc] at hs hcentre hpositive
  have hη := hBnc09RpLoc.1
  have hKsub : bnc04Domain (c-η) c (c+η) ⊆ bnc04Domain uIn c (X ε) := by
    intro p hp
    exact ⟨hleft.trans hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hright⟩
  have hK := Cext206.bn17_uniqueDiff (by linarith : c-η<c) (by linarith : c<c+η)
  have hsK := Model2.isDoubleNullSolution_mono hs hKsub hK
  have hBK := GarfProv.solution_congr
    (Q := fun p => Real.exp (Real.log (Ω ε p)))
    (fun p hp => Real.exp_log (hsK.2.2.2.2.2.1 p hp))
    (fun _ _ => rfl) (fun _ _ => rfl) hsK
  have hTK : centreTriangle (c-η) c ⊆ bnc04Domain (c-η) c (c+η) := by
    intro p hp
    exact ⟨hp.1,hp.2.1.trans hp.2.2,hp.2.1,by linarith [hp.2.2]⟩
  have hTD := hTK.trans hKsub
  apply bnc09RpId_from_solution hBnc09RpLoc (GtMisc.gt19_solution_two hBK)
  · intro p hp hlt
    exact hpositive p (hKsub hp) (by change ¬p.1=p.2; exact hlt.ne)
  · intro t ht
    have hpT : (t,t) ∈ centreTriangle (c-η) c := ⟨ht.1,le_rfl,ht.2⟩
    obtain ⟨hr,hΩ,hrv,_,hφ⟩ := hcentre (t,t) ⟨hTD hpT,rfl⟩
    refine ⟨hr,?_,?_,?_⟩
    · rw [Model2.partialV_subset hTD (uniqueDiffOn_centreTriangle (by linarith)) hpT
        (hs.2.2.2.1.differentiableOn (by norm_num) _ (hTD hpT))]
      exact hrv
    · rw [hΩ,Real.log_one]
    · rw [hφ]
      unfold bncCentreDatum
      ring
  · intro v hv
    obtain ⟨hΩ,hr,hφ⟩ := hcone (c,v) (hConeDomain v hv)
    exact ⟨hr,congrArg Real.log hΩ,hφ⟩

end CriticalCollapse.BnChainC
