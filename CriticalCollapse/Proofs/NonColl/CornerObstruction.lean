module

public import CriticalCollapse.Proofs.NonColl.DirectionalJets
public import CriticalCollapse.Proofs.NonColl.FullWidth
public import CriticalCollapse.Proofs.Gcc258.Agreement

@[expose] public section

namespace CriticalCollapse.NonColl

open Set CentreExt Loc4 Loc4b

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(arXiv v1 L.2439 footnote, BN-06(iv)): a nonzero fifth-radius mismatch
excludes every C4 mixed solution with the given centre and cone data.
The fifth jet is forced by C2 centre uniqueness on the left triangle
and restriction of actual within-domain derivatives, not imposed as
an extra compatibility assumption on the hypothetical solution. -/
theorem nonCollapsingDataDefinition_noC4_of_radiusMismatch
    {a t b Λ : ℝ} {F rc : ℝ → ℝ} {O R Φ : ℝ × ℝ → ℝ}
    (hat : a < t) (htb : t < b) (hΛ : Λ < 0)
    (href : IsDoubleNullSolution 4 Λ (centreTriangle a b) O R Φ)
    (hcref : HasCenterData (centreTriangle a b) F O R Φ)
    (hmismatch : iteratedDerivWithin 5 (fun h => rc (t+h)) (Icc 0 (b-t)) 0 ≠
      iteratedDerivWithin 5 (fun h => R (t,t+h)) (Icc 0 (b-t)) 0) :
    ¬ ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 4 Λ (Geom.kM a t b) Ω r φ ∧
      HasCenterData (Geom.kM a t b) F Ω r φ ∧
      (∀ v ∈ Icc t b, r (t,v) = rc v) := by
  rintro ⟨Ω,r,φ,hs,hc,hcone⟩
  let D := Geom.kM a t b
  let S := centreTriangle a b
  let E := centreTriangle a t
  have hE : UniqueDiffOn ℝ E := uniqueDiffOn_centreTriangle hat
  have hED : E ⊆ D := fun p hp => ⟨hp.1,hp.2.1.trans hp.2.2,hp.2.1,hp.2.2.trans htb.le⟩
  have hES : E ⊆ S := fun p hp => ⟨hp.1,hp.2.1,hp.2.2.trans htb.le⟩
  have hpos : ∀ p ∈ D, p.1 < p.2 → 0 < r p := by
    intro p hp huv
    have H := hc.1 p hp
    exact lt_of_le_of_ne H.1 (fun he => huv.ne (H.2.mp he.symm))
  have hposR : ∀ p ∈ S, p.1 < p.2 → 0 < R p := by
    intro p hp huv
    have H := hcref.1 p hp
    exact lt_of_le_of_ne H.1 (fun he => huv.ne (H.2.mp he.symm))
  have he : EqOn r R E := by
    intro p hp
    have htriE : centreTriangle p.1 p.2 ⊆ E :=
      fun q hq => ⟨hp.1.trans hq.1,hq.2.1,hq.2.2.trans hp.2.2⟩
    have H := Gcc258.gtContC_compareAt hΛ hs href hp.2.1
      (htriE.trans hED) (htriE.trans hES) hpos hposR
      (fun s hst => by
        have hpE : (s,s) ∈ E := ⟨hp.1.trans hst.1,le_rfl,hst.2.trans hp.2.2⟩
        have H := hc.2 (s,s) (hED hpE) rfl
        exact ⟨(hc.1 (s,s) (hED hpE)).2.mpr rfl,H.1,H.2.2.2.2.1,H.2.1⟩)
      (fun s hst => by
        have hpE : (s,s) ∈ E := ⟨hp.1.trans hst.1,le_rfl,hst.2.trans hp.2.2⟩
        have H := hcref.2 (s,s) (hES hpE) rfl
        exact ⟨(hcref.1 (s,s) (hES hpE)).2.mpr rfl,H.1,H.2.2.2.2.1,H.2.1⟩)
    exact H.2.1
  have hp : (t,t) ∈ E := ⟨hat.le,le_rfl,le_rfl⟩
  have hj : ((partialV D)^[5] r) (t,t) = ((partialV S)^[5] R) (t,t) := by
    have hleft := mainNoncollapsing_iteratedDirectionRestrict hED hE hs.2.1
      (0,1) 5 hs.2.2.2.1 hp
    have hright := mainNoncollapsing_iteratedDirectionRestrict hES hE href.2.1
      (0,1) 5 href.2.2.2.1 hp
    exact hleft.symm.trans ((Calc.iterate_partialV_congr 5 he hp).trans hright)
  have hJ : UniqueDiffOn ℝ (Icc 0 (b-t)) := uniqueDiffOn_Icc (sub_pos.mpr htb)
  have hzero : (0:ℝ) ∈ Icc 0 (b-t) := ⟨le_rfl,(sub_pos.mpr htb).le⟩
  have hline : (fun h : ℝ => (t,t)+h • (0,1)) = (fun h : ℝ => (t,t+h)) := by
    funext h
    ext <;> simp
  have hmD : MapsTo (fun h : ℝ => (t,t)+h • (0,1)) (Icc 0 (b-t)) D := by
    rw [hline]
    intro h hh
    exact ⟨hat.le,le_rfl,by linarith [hh.1],by linarith [hh.2]⟩
  have hmS : MapsTo (fun h : ℝ => (t,t)+h • (0,1)) (Icc 0 (b-t)) S := by
    rw [hline]
    intro h hh
    exact ⟨hat.le,by linarith [hh.1],by linarith [hh.2]⟩
  have hrd := nonCollapsingData_affineTraceJets hs.2.1 hJ (t,t) (0,1) hmD 5
    hs.2.2.2.1 0 hzero
  have hRs := nonCollapsingData_affineTraceJets href.2.1 hJ (t,t) (0,1) hmS 5
    href.2.2.2.1 0 hzero
  simp only [show ∀ h : ℝ, (t,t)+h • (0,1) = (t,t+h) from
    fun h => congrFun hline h,zero_smul,add_zero,← partialV_eq_dirD] at hrd hRs
  have hecone : EqOn (fun h => rc (t+h)) (fun h => r (t,t+h)) (Icc 0 (b-t)) := by
    intro h hh
    exact (hcone (t+h) ⟨by linarith [hh.1],by linarith [hh.2]⟩).symm
  apply hmismatch
  rw [iteratedDerivWithin_congr hecone hzero,hrd,hRs,hj]

end CriticalCollapse.NonColl
