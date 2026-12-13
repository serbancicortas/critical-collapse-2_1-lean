module

public import CriticalCollapse.Proofs.RrChainB.I2CoveredDevelopment

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData GammaCe Ri211 RiEps Elem

/-- RR-63-DC2-I2, Region I continuation (RR-63A-CLOSE §3 and
GT-CONT-M): a uniform lapse bound on every fully covered incoming
slice suffices for full coverage. Compactness chooses the last missing
slice; continuity transfers its lapse bound from the covered slices.
This is an analytic continuation helper, not a replacement node contract. -/
theorem rr63Dc2I2_coverageFromCoveredSlices {uIn a c L eps X M : ℝ}
    {F : ℝ → ℝ} {Od rd fd : ℝ × ℝ → ℝ}
    (ha : a < 0) (hbX : vCurveEps c L eps a ≤ X) (hM : 1 ≤ M)
    (m : LocRi191.BackwardDevelopment 3 L (Geom.kM uIn a X) (Geom.dataM uIn a X)
      centerLine F Od rd fd)
    (hSlice : ∀ t ∈ Ioo uIn a,
      regionIEps t a c L eps ⊆ m.domain →
      ∀ p ∈ regionIEps t a c L eps, m.lapse p ≤ M)
    (hCont : ∀ t ∈ Icc uIn a,
      (∀ p ∈ m.domain ∩ regionIEps t a c L eps, m.lapse p ≤ M) →
      regionIEps t a c L eps ⊆ m.domain) :
    regionIEps uIn a c L eps ⊆ m.domain := by
  classical
  let D := regionIEps uIn a c L eps
  obtain ⟨hDc,hDP⟩ := rr63Dc2I2_regionCompactPast ha hbX
  obtain ⟨O,hO,hdom⟩ := m.relativeOpen
  have hDsub : D ⊆ Geom.kM uIn a X := hDP.1
  have hDmem (p : ℝ × ℝ) (hp : p ∈ D) : p ∈ m.domain ↔ p ∈ O := by
    rw [hdom]
    exact ⟨fun h => h.1,fun h => ⟨h,hDsub hp⟩⟩
  have hCone (p : ℝ × ℝ) (hp : p ∈ D) (h : p.1 = a) : p ∈ m.domain :=
    m.contains (Or.inr ⟨h,h ▸ hp.2.2.1,(hDsub hp).2.2.2⟩)
  by_contra hnot
  obtain ⟨p,hp,hpm⟩ := Set.not_subset.mp hnot
  have hBad : (D \ O).Nonempty := ⟨p,hp,fun h => hpm ((hDmem p hp).mpr h)⟩
  obtain ⟨q,hq,hqmax⟩ := hDc.diff hO |>.exists_isMaxOn hBad continuous_fst.continuousOn
  have hqD : q ∈ D := hq.1
  have hqmiss : q ∉ m.domain := fun h => hq.2 ((hDmem q hqD).mp h)
  have hqa : q.1 < a := lt_of_le_of_ne hqD.2.1 (fun h => hqmiss (hCone q hqD h))
  have hAbove (p : ℝ × ℝ) (hp : p ∈ D) (hqp : q.1 < p.1) : p ∈ m.domain := by
    by_contra h
    have hB : p ∈ D \ O := ⟨hp,fun hO => h ((hDmem p hp).mpr hO)⟩
    exact (not_lt_of_ge (hqmax hB)) hqp
  have hAboveBound (p : ℝ × ℝ) (hp : p ∈ D) (hqp : q.1 < p.1) : m.lapse p ≤ M := by
    obtain ⟨t,hqt,htp⟩ := exists_between hqp
    have ht : t ∈ Ioo uIn a := ⟨hqD.1.trans_lt hqt,htp.trans_le hp.2.1⟩
    have hSub : regionIEps t a c L eps ⊆ m.domain := by
      intro z hz
      exact hAbove z ⟨ht.1.le.trans hz.1,hz.2⟩ (hqt.trans_le hz.1)
    exact hSlice t ht hSub p ⟨htp.le,hp.2⟩
  have hBound (p : ℝ × ℝ) (hp : p ∈ m.domain ∩ regionIEps q.1 a c L eps) :
      m.lapse p ≤ M := by
    have hpD : p ∈ D := ⟨hqD.1.trans hp.2.1,hp.2.2⟩
    rcases hp.2.1.lt_or_eq with hlt | heq
    · exact hAboveBound p hpD hlt
    by_cases hdiag : p.1 = p.2
    · rw [(m.centre p ⟨hp.1,hdiag⟩).2.2.1]
      exact hM
    have hpv : p.1 < p.2 := lt_of_le_of_ne hpD.2.2.1 hdiag
    have hpa : p.1 < a := heq ▸ hqa
    let e := min a p.2
    have hpe : p.1 < e := lt_min hpa hpv
    have hseg (s : ℝ) (hs : s ∈ Icc p.1 e) : (s,p.2) ∈ m.domain ∩ D := by
      have hsK : (s,p.2) ∈ Geom.kM uIn a X :=
        ⟨hpD.1.trans hs.1,hs.2.trans (min_le_left _ _),
          hs.2.trans (min_le_right _ _),(hDsub hpD).2.2.2⟩
      exact ⟨m.past.2 p hp.1 _ hsK ⟨hs.1,le_rfl⟩,
        hDP.2 p hpD _ hsK ⟨hs.1,le_rfl⟩⟩
    have hc : ContinuousOn (fun s => m.lapse (s,p.2)) (Icc p.1 e) :=
      m.solution.2.2.1.continuousOn.comp (by fun_prop) (fun s hs => (hseg s hs).1)
    have H : m.lapse (p.1,p.2) ≤ M := by
      apply le_on_closure (s := Ioc p.1 e)
        (f := fun s => m.lapse (s,p.2)) (g := fun _ => M)
      · intro s hs
        exact hAboveBound _ (hseg s ⟨hs.1.le,hs.2⟩).2 (heq ▸ hs.1)
      · simpa only [closure_Ioc hpe.ne] using hc
      · exact continuousOn_const
      · rw [closure_Ioc hpe.ne]
        exact ⟨le_rfl,hpe.le⟩
    exact H
  have hcov := hCont q.1 ⟨hqD.1,hqa.le⟩ hBound
  exact hqmiss (hcov ⟨le_rfl,hqD.2⟩)

end CriticalCollapse.RrChainB
