module

public import CriticalCollapse.Proofs.LocPos.Positivity
public import CriticalCollapse.Proofs.BPIds2.Centre

@[expose] public section

namespace CriticalCollapse.CtxSmall

open Set CentreExt

/-- Graph node SW2-POS: nonnegative radius,
zero diagonal radius and zero centre mass force a positive outgoing centre
slope. All derivatives are within the closed source triangle. -/
theorem sw2Pos_centreSlope {Λ a b : ℝ} {r Ω2 : ℝ × ℝ → ℝ}
    (hab : a < b) (hr : ContDiffOn ℝ 2 r (centreTriangle a b))
    (hΩ : ∀ p ∈ centreTriangle a b, 0 < Ω2 p)
    (hz : ∀ s ∈ Icc a b, r (s,s) = 0)
    (hm : ∀ s ∈ Icc a b,
      4 * (Ω2 (s,s))⁻¹ * partialU (centreTriangle a b) r (s,s) *
        partialV (centreTriangle a b) r (s,s) - Λ * r (s,s)^2 + 1 = 0)
    (hn : ∀ p ∈ centreTriangle a b, 0 ≤ r p) :
    ∀ s ∈ Icc a b, 0 < partialV (centreTriangle a b) r (s,s) := by
  intro s hs
  have hp : (s,s) ∈ centreTriangle a b := ⟨hs.1,le_rfl,hs.2⟩
  have hd := hr.differentiableOn (by norm_num) (s,s) hp
  have hdiag : {t : ℝ | (t,t) ∈ centreTriangle a b} = Icc a b := by
    ext t
    simp [centreTriangle]
  have htan := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal hd
    (fun t ht => hz t ⟨ht.1,ht.2.2⟩)
    (by rw [hdiag]; exact uniqueDiffOn_Icc hab s hs)
    (uniqueDiffOn_centreTriangle hab (s,s) hp) hp
  have hv := BPIds2.gt04_outgoing_nonneg (uniqueDiffOn_centreTriangle hab (s,s) hp)
    hd (fun p hp => hp.2.1) hn (hz s hs) htan
  have hmass := hm s hs
  rw [hz s hs] at hmass
  have hneg : partialU (centreTriangle a b) r (s,s) =
      -partialV (centreTriangle a b) r (s,s) := by linarith
  rw [hneg] at hmass
  have hΩs := hΩ (s,s) hp
  field_simp [hΩs.ne'] at hmass
  nlinarith

/-- Graph node SW2-POS ( §1):
the outgoing centre derivative attains a strictly positive minimum a0, and
r >= a0(v-u) on the entire triangle, hence r > 0 off its centre.
There is no triangle-width restriction or additional regularity premise. -/
theorem sw2Pos {Λ a b : ℝ} {r Ω2 : ℝ × ℝ → ℝ}
    (hab : a < b) (hΛ : Λ ≤ 0)
    (hr : ContDiffOn ℝ 2 r (centreTriangle a b))
    (hΩc : ContinuousOn Ω2 (centreTriangle a b))
    (hΩ : ∀ p ∈ centreTriangle a b, 0 < Ω2 p)
    (hw : ∀ p ∈ centreTriangle a b,
      2 * partialU (centreTriangle a b) (partialV (centreTriangle a b) r) p =
        Λ * Ω2 p * r p)
    (hz : ∀ s ∈ Icc a b, r (s,s) = 0)
    (hm : ∀ s ∈ Icc a b,
      4 * (Ω2 (s,s))⁻¹ * partialU (centreTriangle a b) r (s,s) *
        partialV (centreTriangle a b) r (s,s) - Λ * r (s,s)^2 + 1 = 0)
    (hn : ∀ p ∈ centreTriangle a b, 0 ≤ r p) :
    ∃ a0 > 0, (∃ s ∈ Icc a b, a0 = partialV (centreTriangle a b) r (s,s)) ∧
      (∀ s ∈ Icc a b, a0 ≤ partialV (centreTriangle a b) r (s,s)) ∧
      ∀ p ∈ centreTriangle a b,
        a0 * (p.2-p.1) ≤ r p ∧ (p.1 < p.2 → 0 < r p) := by
  have hc : ContinuousOn (fun s => partialV (centreTriangle a b) r (s,s)) (Icc a b) :=
    (DoubleNull.contDiffOn_partialV (n := 1) hr
      (uniqueDiffOn_centreTriangle hab)).continuousOn.comp
      (continuousOn_id.prodMk continuousOn_id) (fun s hs => ⟨hs.1,le_rfl,hs.2⟩)
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hc
  have hpos := sw2Pos_centreSlope hab hr hΩ hz hm hn s hs
  refine ⟨_, hpos, ⟨s,hs,rfl⟩, hmin, ?_⟩
  have hl := LocPos.locexPos_of_centreLowerBound hpos hr hΛ hΩc
    (fun p hp => (hΩ p hp).le) hw hz hmin
  intro p hp
  exact ⟨(hl p hp).2.1, (hl p hp).2.2.2.2⟩

end CriticalCollapse.CtxSmall
