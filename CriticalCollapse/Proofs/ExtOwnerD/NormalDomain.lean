module

public import CriticalCollapse.Proofs.ExtOwnerD.NormalizedActual
public import CriticalCollapse.Proofs.ExtOwnerD.PastNeighbourhood
public import CriticalCollapse.Proofs.ExtOwnerD.RemainderRestriction
public import CriticalCollapse.Proofs.ExtOwnerD.QuotientRestriction
public import CriticalCollapse.Proofs.Ren227.Domain

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set Filter Topology

/-- Graph node P52P-N: all four actual
normalized functionals are continuous on the full relatively open b-past
classical development, including the data edges and corners. On a compact
past neighbourhood of every point, the top scalar remainder is O(V),
uniformly over that neighbourhood. The only outgoing estimate used is
L1 at j=k. All F1/F2, residual extraction and restriction steps are proved
internally; no quotient continuity or mixed estimate is a hypothesis. -/
theorem p52pN {k : ℕ} {Λ a b T β δ₁ δ₂ C_L : ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hab : a < b) (hb : b < 0) (hT : 0 < T) (hCL : 0 ≤ C_L)
    (hrel : ∃ O, IsOpen O ∧ D=O ∩ (Icc a b ×ˢ Icc 0 T))
    (hpast : Geom.IsBPast (Icc a b ×ˢ Icc 0 T) D)
    (hdata : Geom.dataR a b 0 T ⊆ D)
    (hs : IsDoubleNullSolution k Λ D Ω2 r φ)
    (hrpos : ∀ p ∈ D, 0 < r p) :
    let c := fun i u => ((partialV D)^[i] φ) (u,0)
    let ψ := fun p => φ p-Ren227.taylorVPart k c 0 p
    (∀ V ∈ Icc 0 T, |((partialV D)^[k] ψ) (b,V)| ≤ C_L*V*|b|^(((k:ℝ)+1)*β)) →
    (∀ i : ℕ, i ≤ k-1 →
      ContinuousOn (P5a288.exteriorQ1 D D r r β δ₁ i) D ∧
      ContinuousOn (P5a288.exteriorQ2 D D Ω2 Ω2 β δ₂ i) D ∧
      ContinuousOn (P5a288.exteriorQ3 D ψ b β i) D ∧
      ContinuousOn (P5a288.exteriorQ4 D ψ b β i) D) ∧
    (∀ p ∈ D, ∃ a' T' C : ℝ, a ≤ a' ∧ a' < b ∧ 0 < T' ∧ T' ≤ T ∧ 0 < C ∧
      p ∈ Icc a' b ×ˢ Icc 0 T' ∧ Icc a' b ×ˢ Icc 0 T' ⊆ D ∧
      Icc a' b ×ˢ Icc 0 T' ∈ 𝓝[D] p ∧
      ∀ q ∈ Icc a' b ×ˢ Icc 0 T', |((partialV D)^[k] ψ) q| ≤ C*q.2) := by
  let I := Icc a b
  let c := fun i u => ((partialV D)^[i] φ) (u,0)
  let ψ := fun p => φ p-Ren227.taylorVPart k c 0 p
  have hbottom : ∀ u ∈ I, (u,0) ∈ D := fun u hu => hdata (Or.inr ⟨hu,rfl⟩)
  obtain ⟨t₀,ht₀,ht₀T,hstrip⟩ := Ren227.exists_bottomStrip hT hrel hbottom
  let Q₀ := I ×ˢ Icc 0 t₀
  have hQ₀ : UniqueDiffOn ℝ Q₀ := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc ht₀)
  have hs₀ := Model2.isDoubleNullSolution_mono hs hstrip hQ₀
  have hIn : I.Nontrivial := ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
  have hJ₀n : (Icc (0:ℝ) t₀).Nontrivial := ⟨0,⟨le_rfl,ht₀.le⟩,t₀,⟨ht₀.le,le_rfl⟩,ht₀.ne⟩
  have h0₀ : (0:ℝ) ∈ Icc 0 t₀ := ⟨le_rfl,ht₀.le⟩
  have hCc := (boundary_jets_contDiffOn ordConnected_Icc ordConnected_Icc hIn hJ₀n hs₀
    (fun q hq => hrpos q (hstrip hq)) h0₀).1
  have hc : ∀ j ≤ k, DifferentiableOn ℝ (c j) I := by
    intro j hj
    apply ((hCc j hj).differentiableOn one_ne_zero).congr
    intro u hu
    exact (Ren227.iterate_partialV_subset hstrip hQ₀ hs.2.1 hs.2.2.2.2.1 hj
      (show (u,0) ∈ Q₀ from ⟨hu,h0₀⟩)).symm
  have hDI : D ⊆ I ×ˢ (univ : Set ℝ) := fun p hp => ⟨(hpast.1 hp).1,mem_univ _⟩
  dsimp only
  intro hL1
  have hlocal : ∀ p ∈ D, ∃ a' T' C : ℝ,
      a ≤ a' ∧ a' < b ∧ 0 < T' ∧ T' ≤ T ∧ 0 < C ∧
      p ∈ Icc a' b ×ˢ Icc 0 T' ∧ Icc a' b ×ˢ Icc 0 T' ⊆ D ∧
      Icc a' b ×ˢ Icc 0 T' ∈ 𝓝[D] p ∧
      (∀ q ∈ Icc a' b ×ˢ Icc 0 T', |((partialV D)^[k] ψ) q| ≤ C*q.2) ∧
      (∀ i : ℕ, i ≤ k-1 →
        ContinuousOn (P5a288.exteriorQ1 D D r r β δ₁ i) (Icc a' b ×ˢ Icc 0 T') ∧
        ContinuousOn (P5a288.exteriorQ2 D D Ω2 Ω2 β δ₂ i) (Icc a' b ×ˢ Icc 0 T') ∧
        ContinuousOn (P5a288.exteriorQ3 D ψ b β i) (Icc a' b ×ˢ Icc 0 T') ∧
        ContinuousOn (P5a288.exteriorQ4 D ψ b β i) (Icc a' b ×ˢ Icc 0 T')) := by
    intro p hp
    obtain ⟨a',T',haa,hab',hT',hTT,hpQ,hQD,hQN⟩ :=
      exists_past_rectangle_neighbourhood hab hT hrel hpast hp
    let A := Icc a' b
    let Q := A ×ˢ Icc 0 T'
    let cQ := fun i u => ((partialV Q)^[i] φ) (u,0)
    let ψQ := fun p => φ p-Ren227.taylorVPart k cQ 0 p
    have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hab').prod (uniqueDiffOn_Icc hT')
    have hAI : A ⊆ I := Icc_subset_Icc haa le_rfl
    have hRes := remainderJets_restrict hT' hAI hDI hQD hQ hs.2.1 hs.2.2.2.2.1 hc
    have hsQ := Model2.isDoubleNullSolution_mono hs hQD hQ
    have hR (j : ℕ) (hj : j ≤ k+1) : EqOn ((partialV Q)^[j] r) ((partialV D)^[j] r) Q :=
      Ren227.iterate_partialV_subset hQD hQ hs.2.1 hs.2.2.2.1 hj
    have hω : ContDiffOn ℝ k (fun p => Real.log (Ω2 p)) D :=
      hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
    have hO (j : ℕ) (hj : j ≤ k) : EqOn ((partialV Q)^[j] (fun q => Real.log (Ω2 q)))
        ((partialV D)^[j] (fun q => Real.log (Ω2 q))) Q :=
      Ren227.iterate_partialV_subset hQD hQ hs.2.1 hω hj
    have hLQ : ∀ V ∈ Icc 0 T', |((partialV Q)^[k] ψQ) (b,V)| ≤ C_L*V*|b|^(((k:ℝ)+1)*β) := by
      intro V hV
      rw [hRes.2.1 k le_rfl (show (b,V) ∈ Q from ⟨⟨hab'.le,le_rfl⟩,hV⟩)]
      exact hL1 V ⟨hV.1,hV.2.trans hTT⟩
    have hNQ := p52pN_actual_quotients_on_rectangle (β := β) (δ₁ := δ₁) (δ₂ := δ₂)
      hab' hb hT' hCL hsQ (fun q hq => hrpos q (hQD hq)) hLQ
    obtain ⟨⟨C,hC,hbound⟩,hcont⟩ := hNQ
    refine ⟨a',T',C,haa,hab',hT',hTT,hC,hpQ,hQD,hQN,?_,?_⟩
    · intro q hq
      rw [← hRes.2.1 k le_rfl hq]
      exact hbound q hq
    · intro i hi
      have hik : i+1 ≤ k := by have := hs.1; omega
      have heq := normalized_quotients_restrict (β := β) (δ₁ := δ₁) (δ₂ := δ₂) hR hO hRes.2.1 hRes.2.2 i hik
      have hcQ := hcont i hi
      exact ⟨hcQ.1.congr heq.1.symm,hcQ.2.1.congr heq.2.1.symm,
        hcQ.2.2.1.congr heq.2.2.1.symm,hcQ.2.2.2.congr heq.2.2.2.symm⟩
  have hcont : ∀ i : ℕ, i ≤ k-1 → ∀ p ∈ D,
      ContinuousWithinAt (P5a288.exteriorQ1 D D r r β δ₁ i) D p ∧
      ContinuousWithinAt (P5a288.exteriorQ2 D D Ω2 Ω2 β δ₂ i) D p ∧
      ContinuousWithinAt (P5a288.exteriorQ3 D ψ b β i) D p ∧
      ContinuousWithinAt (P5a288.exteriorQ4 D ψ b β i) D p := by
    intro i hi p hp
    obtain ⟨a',T',C,_haa,_hab,_hT,_hTT,_hC,hpQ,_hQD,hQN,_hbound,hcont⟩ := hlocal p hp
    have hcQ := hcont i hi
    exact ⟨(hcQ.1 p hpQ).mono_of_mem_nhdsWithin hQN,
      (hcQ.2.1 p hpQ).mono_of_mem_nhdsWithin hQN,
      (hcQ.2.2.1 p hpQ).mono_of_mem_nhdsWithin hQN,
      (hcQ.2.2.2 p hpQ).mono_of_mem_nhdsWithin hQN⟩
  refine ⟨?_,?_⟩
  · intro i hi
    exact ⟨fun p hp => (hcont i hi p hp).1,fun p hp => (hcont i hi p hp).2.1,
      fun p hp => (hcont i hi p hp).2.2.1,fun p hp => (hcont i hi p hp).2.2.2⟩
  · intro p hp
    obtain ⟨a',T',C,haa,hab',hT',hTT,hC,hpQ,hQD,hQN,hbound,_hcont⟩ := hlocal p hp
    exact ⟨a',T',C,haa,hab',hT',hTT,hC,hpQ,hQD,hQN,hbound⟩

end CriticalCollapse.ExtOwnerD
