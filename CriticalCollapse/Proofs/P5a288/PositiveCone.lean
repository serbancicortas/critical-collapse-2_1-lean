module

public import CriticalCollapse.Proofs.Pa236.PositiveJets
public import CriticalCollapse.Proofs.Ren227.Main

@[expose] public section
namespace CriticalCollapse.P5a288
open Set

/-- Graph node P:main-proposition-auxiliary-exterior-region#pointwise-dv-phi-low
(source L1833–1842,L1971–1973,L1996–2003): positivity on the source
cone suffices for differentiability of the background scalar coefficients
and vanishing of the correction jets. A positive background strip is
obtained by compactness and its jets agree with the original ones.
No positivity away from the source cone is imposed on callers. -/
theorem renormalizedField_of_positiveCone {k : ℕ} {Λ uIn ε T S : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hε : 0 < ε) (hεin : ε < -uIn)
    (hT : 0 < T) (hS : 0 < S)
    (hs : IsDoubleNullSolution k Λ (Icc uIn (-ε) ×ˢ Icc (-S) 0) Ω2 r φ)
    (hr0 : ∀ u ∈ Icc uIn (-ε), 0 < r (u,0))
    {y : ℝ → ℝ} (hy : ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T))
    (hy0 : y 0 = r (-ε,0))
    (hy1 : derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε r 1)
    (m : Data223.AuxiliaryDevelopment k Λ uIn ε T S Ω2 r φ y) :
    let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
    let ψ := Ren227.renormalizedScalarField k B φ m.scalar
    (∀ j ≤ k, DifferentiableOn ℝ (fun u => ((partialV B)^[j] φ) (u,0)) (Icc uIn (-ε))) ∧
    (∀ V ∈ Icc 0 T, ψ (-ε,V) = 0) ∧
    (∀ u ∈ Icc uIn (-ε), ψ (u,0) = 0 ∧
      ∀ j ≤ k, ((partialV m.domain)^[j] ψ) (u,0) = 0) := by
  have hab : uIn < -ε := by linarith
  let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
  obtain ⟨s,hspos,hsS,hrpos⟩ := Pa236.p52gPa_positive_background_strip hS
    hs.2.2.2.1.continuousOn hr0
  let Bs := Icc uIn (-ε) ×ˢ Icc (-s) 0
  have hBs : Bs ⊆ B := prod_mono Subset.rfl (Icc_subset_Icc (by linarith) le_rfl)
  have hBsU : UniqueDiffOn ℝ Bs :=
    (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc (by linarith))
  have hsols := Model2.isDoubleNullSolution_mono hs hBs hBsU
  have h0 : (0:ℝ) ∈ Icc (-s) 0 := ⟨by linarith,le_rfl⟩
  have hjet {N j : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ N f B) (hj : j ≤ N)
      {u : ℝ} (hu : u ∈ Icc uIn (-ε)) :
      ((partialV Bs)^[j] f) (u,0) = ((partialV B)^[j] f) (u,0) :=
    Ren227.iterate_partialV_subset hBs hBsU hs.2.1 hf hj ⟨hu,h0⟩
  have hfjet {N j : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ N f B) (hj : j ≤ N) :
      Data223.backgroundJet s ε f j = Data223.backgroundJet S ε f j := by
    rw [Data223.backgroundJet_eq_partialV hab hspos hBsU (hf.mono hBs) hj,
      Data223.backgroundJet_eq_partialV hab hS hs.2.1 hf hj]
    exact hjet hf hj ⟨hab.le,le_rfl⟩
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
  have hc := Ren227.backgroundCoefficients_differentiable hab ordConnected_Icc
    (show (Icc (-s) 0).Nontrivial from
      ⟨-s,⟨le_rfl,by linarith⟩,0,h0,by linarith⟩) h0 hsols hrpos
  have hren := Ren227.mainPropositionAuxiliaryExteriorRegion_renormalizedFieldDefinition
    hε hεin hT hspos hsols hrpos hy hy0 hy1s ms
  have hψ : EqOn (Ren227.renormalizedScalarField k Bs φ m.scalar)
      (Ren227.renormalizedScalarField k B φ m.scalar) m.domain := by
    intro p hp
    unfold Ren227.renormalizedScalarField Ode.taylorPoly
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only
    rw [hjet hs.2.2.2.2.1 (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj)
      (m.sub hp).1]
  refine ⟨?_,?_,?_⟩
  · intro j hj
    apply (hc j hj).congr
    intro u hu
    exact (hjet hs.2.2.2.2.1 hj hu).symm
  · intro V hV
    have hp : (-ε,V) ∈ m.domain := m.contains (Or.inl ⟨rfl,hV⟩)
    rw [← hψ hp]
    exact hren.2.1 V hV
  · intro u hu
    have hp : (u,0) ∈ m.domain := m.contains (Or.inr ⟨hu,rfl⟩)
    constructor
    · rw [← hψ hp]
      exact (hren.2.2 u hu).1
    · intro j hj
      rw [← Calc.iterate_partialV_congr j hψ hp]
      exact (hren.2.2 u hu).2 j hj

end CriticalCollapse.P5a288
