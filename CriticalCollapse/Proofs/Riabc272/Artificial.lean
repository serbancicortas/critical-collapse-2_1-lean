module

public import CriticalCollapse.Proofs.Gcc258.Construction
public import CriticalCollapse.Proofs.Ap263.Basic
public import CriticalCollapse.Proofs.Riabc272.Region
public import CriticalCollapse.Section3.PhiCenterLog

@[expose] public section
namespace CriticalCollapse.Riabc272
open Set Geom LocRi191 Gcc258 CentreExt GtCore148 SmallSet2.Unique Loc4 GtCt14

/-- Graph node RIA-BC, DM2–DM3: restricting
a classical centre triangle to its right half produces the artificial
outgoing cone, including its within-edge Ray constraint and vertex jet. -/
theorem riaBc_mixedData_of_triangle {k : ℕ} {Λ uIn s η : ℝ} {a : ℝ → ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hη : 0 < η) (hleft : uIn ≤ s-η)
    (ha : ContDiffOn ℝ (k+1 : ℕ) a (Icc uIn s))
    (hs : IsDoubleNullSolution k Λ (centreTriangle (s-η) (s+η)) Ω r φ)
    (hpos : ∀ p ∈ centreTriangle (s-η) (s+η), p.1 < p.2 → 0 < r p)
    (hc : ∀ t ∈ Icc (s-η) (s+η), r (t,t) = 0 ∧
      partialV (centreTriangle (s-η) (s+η)) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = a t) :
    MixedData k Λ uIn s (s+η) η a
      (fun v => (r (s,v),Real.log (Ω (s,v)),φ (s,v))) Ω r φ := by
  let T := centreTriangle (s-η) (s+η)
  let Q := kM (s-η) s (s+η)
  let R := Icc (s-η) s ×ˢ Icc s (s+η)
  have hQT : Q ⊆ T := fun p hp => ⟨hp.1,hp.2.2.1,hp.2.2.2⟩
  have hRT : R ⊆ T := fun p hp => ⟨hp.1.1,hp.1.2.trans hp.2.1,hp.2.2⟩
  have hQdiff : UniqueDiffOn ℝ Q := gtContU_uniqueDiff_kM (by linarith) (by linarith)
  have hRdiff : UniqueDiffOn ℝ R := (uniqueDiffOn_Icc (by linarith : s-η<s)).prod
    (uniqueDiffOn_Icc (by linarith : s<s+η))
  have hsolR := Model2.isDoubleNullSolution_mono hs hRT hRdiff
  have hsolR' : IsDoubleNullSolution k Λ (uIcc s (s-η) ×ˢ uIcc s (s+η)) Ω r φ := by
    simpa only [uIcc_of_ge (by linarith : s-η ≤ s),
      uIcc_of_le (by linarith : s ≤ s+η)] using hsolR
  obtain ⟨_,hcone,_,hrad,_,hray⟩ := gt23_rectangle_edgeData
    (by linarith : s ≠ s-η) (by linarith : s ≠ s+η) hsolR'
  have hsT : (s,s) ∈ T := ⟨by linarith,le_rfl,by linarith⟩
  have hslice := Ap263.sliceV
    (hs.2.2.2.1.differentiableOn (by norm_num) (s,s) hsT)
    (I := Icc s (s+η)) (fun v hv => ⟨by linarith,hv.1,hv.2⟩)
  refine ⟨hs.1,by linarith,hη,hleft,le_rfl,ha,?_,?_,?_,?_,?_,
    Model2.isDoubleNullSolution_mono hs hQT hQdiff,?_,?_,?_⟩
  · simpa only [uIcc_of_le (by linarith : s ≤ s+η)] using hcone
  · simpa only [uIcc_of_le (by linarith : s ≤ s+η)] using hrad
  · simpa only [uIcc_of_le (by linarith : s ≤ s+η)] using hray
  · have hcs := hc s ⟨by linarith,by linarith⟩
    exact ⟨hcs.1,(hslice.derivWithin (uniqueDiffOn_Icc (by linarith) s
      ⟨le_rfl,by linarith⟩)).trans hcs.2.1,by rw [hcs.2.2.1,Real.log_one]⟩
  · intro v hv
    exact hpos (s,v) ⟨by linarith,hv.1.le,hv.2⟩ hv.1
  · intro p hp hn
    exact hpos p (hQT hp) (lt_of_le_of_ne hp.2.2.1 hn)
  · intro t ht
    have htT : t ∈ Icc (s-η) (s+η) := ⟨ht.1,by linarith [ht.2]⟩
    have hct := hc t htT
    have htQ : (t,t) ∈ Q := ⟨ht.1,ht.2,le_rfl,by linarith [ht.2]⟩
    refine ⟨hct.1,?_,hct.2.2⟩
    exact (Model2.partialV_subset hQT hQdiff htQ
      (hs.2.2.2.1.differentiableOn (by norm_num) _ (hQT htQ))).trans hct.2.1
  · intro v hv
    rfl

/-- Graph node RIA-BC, artificial-cone construction: for the logarithmic centre datum, choose eta using only
the whole C² datum radius on [u_in,s/2], then obtain genuine DM data
in every prescribed classical order. No local-solution premise is added. -/
theorem riaBc_artificialCone {k : ℕ} (hk : 2 ≤ k) {Λ c uIn s : ℝ}
    (hΛ : Λ < 0) (hus : uIn < s) (hs : s < 0) :
    ∃ η > 0, η ≤ min (|s|/2) ((s-uIn)/2) ∧
      2*η ≤ mixedCentreCutoff Λ uIn (s/2) (phiCenterLog c) ∧
      ∃ Ω r φ : ℝ × ℝ → ℝ,
        MixedData k Λ uIn s (s+η) η (phiCenterLog c)
          (fun v => (r (s,v),Real.log (Ω (s,v)),φ (s,v))) Ω r φ := by
  let a := phiCenterLog c
  let η₀ := min (|s|/2) ((s-uIn)/2)
  have hη₀ : 0 < η₀ := lt_min
    (div_pos (abs_pos.mpr hs.ne) (by norm_num))
    (div_pos (sub_pos.mpr hus) (by norm_num))
  let η := mixedCentreWidth Λ uIn (s/2) η₀ a
  obtain ⟨hη,hηbound,hηcut⟩ := gtContC_centreWidth (Λ := Λ) (u₁ := uIn)
    (uS := s/2) (a := a) hη₀
  change 0 < η at hη
  change 2*η ≤ η₀ at hηbound
  have hηsmall : η ≤ η₀ := by linarith
  have hηleft : uIn ≤ s-η := by
    have := hηsmall.trans (min_le_right _ _)
    linarith
  have hηright : s+η ≤ s/2 := by
    have hh := hηsmall.trans (min_le_left _ _)
    rw [abs_of_neg hs] at hh
    linarith
  have hwhole : ContDiffOn ℝ (k+1 : ℕ) a (Icc uIn (s/2)) := by
    dsimp only [a,phiCenterLog]
    apply ContDiffOn.mul contDiffOn_const
    apply ContDiffOn.log (contDiffOn_id.neg)
    intro t ht
    have ht0 : t < 0 := ht.2.trans_lt (by linarith)
    exact neg_ne_zero.mpr ht0.ne
  obtain ⟨X,hX,_,hsol,_⟩ := gtContC_centreTriangle hk hΛ (by linarith : uIn<s/2)
    hwhole (show 0 < 2*η by positivity) hηleft
    (show (s-η)+2*η ≤ s/2 by linarith) hηcut
  have he : s-η+2*η = s+η := by ring
  rw [he] at hsol
  have hc := gtContC_centreConditions hΛ (show 0 < 2*η by positivity) hX
  rw [he] at hc
  obtain ⟨_,_,hp⟩ := gtCt14_constraints hΛ (show 0 < 2*η by positivity) hX
  rw [he] at hp
  refine ⟨η,hη,hηsmall,hηcut,(fun p => Real.exp (toNullField X.2.1 p)),
    toNullField X.1,toNullField X.2.2,?_⟩
  exact riaBc_mixedData_of_triangle hη hηleft
    (hwhole.mono (Icc_subset_Icc le_rfl (by linarith))) hsol hp hc

end CriticalCollapse.Riabc272
