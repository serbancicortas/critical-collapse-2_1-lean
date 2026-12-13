module

public import CriticalCollapse.Proofs.Pa236.Domain

@[expose] public section
namespace CriticalCollapse.Pa236
open Set

/-- Graph node P52G-PA (P52-GAPS L60, Step 0): positivity on the
compact source cone extends to some one-sided background strip. Its width
is qualitative and does not enter any estimate constant or threshold. -/
theorem p52gPa_positive_background_strip {a b S : ℝ} {r : ℝ × ℝ → ℝ}
    (hS : 0 < S)
    (hr : ContinuousOn r (Icc a b ×ˢ Icc (-S) 0))
    (hpos : ∀ u ∈ Icc a b, 0 < r (u,0)) :
    ∃ s : ℝ, 0 < s ∧ s ≤ S ∧
      ∀ p ∈ Icc a b ×ˢ Icc (-s) 0, 0 < r p := by
  let B := Icc a b ×ˢ Icc (-S) 0
  obtain ⟨O,hO,he⟩ := continuousOn_iff'.mp hr (Ioi 0) isOpen_Ioi
  let E : Set (ℝ × ℝ) := Icc a b ×ˢ {0}
  have hE : IsCompact E := isCompact_Icc.prod isCompact_singleton
  have hEO : E ⊆ O := by
    intro p hp
    have hp0 : p.2 = 0 := hp.2
    have hpB : p ∈ B := ⟨hp.1,by rw [hp0]; constructor <;> linarith⟩
    have hpP : p ∈ r ⁻¹' Ioi 0 ∩ B := by
      refine ⟨?_,hpB⟩
      change 0 < r p
      have heq : p = (p.1,0) := Prod.ext rfl hp0
      rw [heq]
      exact hpos p.1 hp.1
    rw [he] at hpP
    exact hpP.1
  obtain ⟨δ,hδ,hthick⟩ := hE.exists_cthickening_subset_open hO hEO
  refine ⟨min S δ,lt_min hS hδ,min_le_left _ _,?_⟩
  intro p hp
  have hpB : p ∈ B := ⟨hp.1,by
    constructor
    · linarith [hp.2.1,min_le_left S δ]
    · exact hp.2.2⟩
  have hpO : p ∈ O := hthick (Metric.mem_cthickening_of_dist_le p (p.1,0) δ E
    ⟨hp.1,rfl⟩ (by
      have hh : -p.2 ≤ δ := by linarith [hp.2.1,min_le_right S δ]
      simpa only [Prod.dist_eq,dist_self,Real.dist_eq,sub_zero,
        abs_of_nonpos hp.2.2,max_eq_right (neg_nonneg.mpr hp.2.2)] using hh))
  have hpP : p ∈ O ∩ B := ⟨hpO,hpB⟩
  rw [← he] at hpP
  exact hpP.1

/-- Graph node P52G-PA (P52-GAPS L60; source L1971–1973): the landed
bottom-jet provider only needs positivity on the cone. Restricting to a
positive background strip preserves every characteristic Taylor coefficient,
so positivity away from the source cone is not a new hypothesis. -/
theorem p52gPa_development_bottomJets {k : ℕ} {Λ uIn ε T S : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hεin : ε < -uIn) (hT : 0 < T) (hS : 0 < S)
    (hs : IsDoubleNullSolution k Λ (Icc uIn (-ε) ×ˢ Icc (-S) 0) Ω2 r φ)
    (hr0 : ∀ u ∈ Icc uIn (-ε), 0 < r (u,0))
    {y : ℝ → ℝ} (hy : ContDiffOn ℝ (k+1 : ℕ) y (Icc 0 T))
    (hy0 : y 0 = r (-ε,0))
    (hy1 : derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε r 1)
    (m : Data223.AuxiliaryDevelopment k Λ uIn ε T S Ω2 r φ y) :
    ∀ u ∈ Icc uIn (-ε),
      (∀ j ≤ k+1, ((partialV m.domain)^[j] m.radius) (u,0) =
        ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[j] r) (u,0)) ∧
      (∀ j ≤ k, ((partialV m.domain)^[j] (fun p => Real.log (m.lapse p))) (u,0) =
        ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[j]
          (fun p => Real.log (Ω2 p))) (u,0)) := by
  have hab : uIn < -ε := by linarith
  let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
  obtain ⟨s,hspos,hsS,hrpos⟩ := p52gPa_positive_background_strip hS
    hs.2.2.2.1.continuousOn hr0
  let Bs := Icc uIn (-ε) ×ˢ Icc (-s) 0
  have hBs : Bs ⊆ B := prod_mono Subset.rfl (Icc_subset_Icc (by linarith) le_rfl)
  have hBsU : UniqueDiffOn ℝ Bs := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc (by linarith))
  have hsols := Model2.isDoubleNullSolution_mono hs hBs hBsU
  have hfjet {N j : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ N f B) (hj : j ≤ N) :
      Data223.backgroundJet s ε f j = Data223.backgroundJet S ε f j := by
    rw [Data223.backgroundJet_eq_partialV hab hspos hBsU (hf.mono hBs) hj,
      Data223.backgroundJet_eq_partialV hab hS hs.2.1 hf hj]
    exact Ren227.iterate_partialV_subset hBs hBsU hs.2.1 hf hj
      ⟨⟨hab.le,le_rfl⟩,by constructor <;> linarith⟩
  have hlog : ContDiffOn ℝ k (fun p => Real.log (Ω2 p)) B :=
    hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hpoly {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ k f B) :
      Ode.taylorPoly k (Data223.backgroundJet s ε f) =
        Ode.taylorPoly k (Data223.backgroundJet S ε f) := by
    funext V
    unfold Ode.taylorPoly
    apply Finset.sum_congr rfl
    intro j hj
    rw [hfjet hf (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj)]
  have hdata : Data223.auxiliaryDatum k ε s Ω2 r φ y =
      Data223.auxiliaryDatum k ε S Ω2 r φ y := by
    funext p
    unfold Data223.auxiliaryDatum
    congr 1
    funext V
    change (y V,Ode.taylorPoly k (Data223.backgroundJet s ε (fun p => Real.log (Ω2 p))) V,
      Ode.taylorPoly k (Data223.backgroundJet s ε φ) V) =
      (y V,Ode.taylorPoly k (Data223.backgroundJet S ε (fun p => Real.log (Ω2 p))) V,
      Ode.taylorPoly k (Data223.backgroundJet S ε φ) V)
    rw [hpoly hlog,hpoly hs.2.2.2.2.1]
  let ms : Data223.AuxiliaryDevelopment k Λ uIn ε T s Ω2 r φ y :=
    { domain := m.domain, lapse := m.lapse, radius := m.radius, scalar := m.scalar,
      sub := m.sub, relativeOpen := m.relativeOpen, past := m.past, contains := m.contains,
      solution := m.solution, positive := m.positive, centre := m.centre,
      data := by simpa only [hdata] using m.data }
  have hy1s : derivWithin y (Icc 0 T) 0 = Data223.backgroundJet s ε r 1 := by
    rw [hfjet hs.2.2.2.1 (by omega)]
    exact hy1
  have hjs := Bt233.development_bottomJets hεin hT hspos hsols hrpos hy hy0 hy1s ms
  intro u hu
  constructor
  · intro j hj
    exact ((hjs u hu).1 j hj).trans (Ren227.iterate_partialV_subset hBs hBsU hs.2.1
      hs.2.2.2.1 hj ⟨hu,by constructor <;> linarith⟩)
  · intro j hj
    exact ((hjs u hu).2 j hj).trans (Ren227.iterate_partialV_subset hBs hBsU hs.2.1
      hlog hj ⟨hu,by constructor <;> linarith⟩)

end CriticalCollapse.Pa236
