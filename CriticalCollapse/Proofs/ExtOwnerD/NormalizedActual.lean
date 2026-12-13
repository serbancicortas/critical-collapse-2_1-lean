module

public import CriticalCollapse.Proofs.ExtOwnerD.NormalizedMain
public import CriticalCollapse.Proofs.ExtOwnerD.RemainderIdentities
public import CriticalCollapse.Proofs.P5a288.Normalized

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set MeasureTheory

/-- Graph node P52P-N, source
quotients on a compact characteristic rectangle: Q1–Q4 are the existing
source definitions, evaluated on the actual Taylor-subtracted field.
Their joint continuity includes the entire V=0 edge and both corners.
The top O(V) constant is uniform on this rectangle. -/
theorem p52pN_actual_quotients_on_rectangle {k : ℕ} {Λ a b T β δ₁ δ₂ C_L : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hab : a < b) (hb : b < 0) (hT : 0 < T) (hCL : 0 ≤ C_L)
    (hs : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ω2 r φ)
    (hrpos : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < r p) :
    let D := Icc a b ×ˢ Icc 0 T
    let c := fun i u => ((partialV D)^[i] φ) (u,0)
    let ψ := fun p => φ p-Ren227.taylorVPart k c 0 p
    (∀ V ∈ Icc 0 T, |((partialV D)^[k] ψ) (b,V)| ≤ C_L*V*|b|^(((k:ℝ)+1)*β)) →
    (∃ C : ℝ, 0 < C ∧ ∀ p ∈ D, |((partialV D)^[k] ψ) p| ≤ C*p.2) ∧
    ∀ i : ℕ, i ≤ k-1 →
      ContinuousOn (P5a288.exteriorQ1 D D r r β δ₁ i) D ∧
      ContinuousOn (P5a288.exteriorQ2 D D Ω2 Ω2 β δ₂ i) D ∧
      ContinuousOn (P5a288.exteriorQ3 D ψ b β i) D ∧
      ContinuousOn (P5a288.exteriorQ4 D ψ b β i) D := by
  let I := Icc a b
  let J := Icc 0 T
  let D := I ×ˢ J
  let c := fun i u => ((partialV D)^[i] φ) (u,0)
  let ψ := fun p => φ p-Ren227.taylorVPart k c 0 p
  have hIn : I.Nontrivial := ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
  have hJn : J.Nontrivial := ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩
  have h0 : (0:ℝ) ∈ J := ⟨le_rfl,hT.le⟩
  have hid := remainderJets_eq_actual ordConnected_Icc ordConnected_Icc hIn hJn h0 hs hrpos
  dsimp only
  intro hL1
  have hL1' : ∀ V ∈ J, |scalarRemainderJet k D φ k (b,V)| ≤ C_L*V*|b|^(((k:ℝ)+1)*β) := by
    intro V hV
    rw [← hid.1 k le_rfl ⟨⟨hab.le,le_rfl⟩,hV⟩]
    exact hL1 V hV
  obtain ⟨⟨C,hC,hbound⟩,hN⟩ := p52pN_on_rectangle (δ₁ := δ₁) (δ₂ := δ₂) hab hb hT hCL hs hrpos hL1'
  refine ⟨⟨C,hC,?_⟩,?_⟩
  · intro p hp
    rw [hid.1 k le_rfl hp]
    exact hbound p hp
  · intro i hi
    obtain ⟨Q1,Q2,Q3,Q4,hQ1,hQ2,hQ3,hQ4,hmatch,hboundary⟩ := hN i hi
    have hik : i+1 ≤ k := by have := hs.1; omega
    have hFlux : ∀ p ∈ D, P5a288.exteriorFluxU D ψ b i p=
        ∫ s in p.1..b, |s| *(mixedScalarRemainderJet k I D φ i (s,p.2))^2 := by
      intro p hp
      apply intervalIntegral.integral_congr
      intro s hs'
      rw [uIcc_of_le hp.1.2] at hs'
      dsimp only [P5a288.exteriorFluxU]
      rw [hid.2.2 i hik (show (s,p.2) ∈ D from ⟨⟨hp.1.1.trans hs'.1,hs'.2⟩,hp.2⟩)]
    have hEnergy : ∀ p ∈ D, P5a288.exteriorEnergyV D ψ b i p=
        (∫ t in (0:ℝ)..p.2, (scalarRemainderJet k D φ (i+1) (p.1,t))^2)+
          (∫ s in p.1..b, ∫ t in (0:ℝ)..p.2, |s|⁻¹*(scalarRemainderJet k D φ (i+1) (s,t))^2) := by
      intro p hp
      apply congrArg₂ (fun x y : ℝ => x+y)
      · apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hp.2.1] at ht
        dsimp only
        rw [hid.1 (i+1) hik (show (p.1,t) ∈ D from ⟨hp.1,⟨ht.1,ht.2.trans hp.2.2⟩⟩)]
      · apply intervalIntegral.integral_congr
        intro s hs'
        rw [uIcc_of_le hp.1.2] at hs'
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hp.2.1] at ht
        dsimp only
        rw [hid.1 (i+1) hik (show (s,t) ∈ D from ⟨⟨hp.1.1.trans hs'.1,hs'.2⟩,⟨ht.1,ht.2.trans hp.2.2⟩⟩)]
    refine ⟨hQ1.continuousOn.congr ?_,hQ2.continuousOn.congr ?_,
      hQ3.continuousOn.congr ?_,hQ4.continuousOn.congr ?_⟩
    · intro p hp
      by_cases hz : p.2=0
      · rw [P5a288.exteriorQ1,ite_eq_left hz]
        simpa only [← hz] using (hboundary p.1 hp.1).1.symm
      · rw [P5a288.exteriorQ1,ite_eq_right hz]
        exact (hmatch p hp (lt_of_le_of_ne hp.2.1 (Ne.symm hz))).1.symm
    · intro p hp
      by_cases hz : p.2=0
      · rw [P5a288.exteriorQ2,ite_eq_left hz]
        simpa only [← hz] using (hboundary p.1 hp.1).2.1.symm
      · rw [P5a288.exteriorQ2,ite_eq_right hz]
        exact (hmatch p hp (lt_of_le_of_ne hp.2.1 (Ne.symm hz))).2.1.symm
    · intro p hp
      by_cases hz : p.2=0
      · rw [P5a288.exteriorQ3,ite_eq_left hz]
        simpa only [← hz] using (hboundary p.1 hp.1).2.2.1.symm
      · rw [P5a288.exteriorQ3,ite_eq_right hz,hFlux p hp]
        exact (hmatch p hp (lt_of_le_of_ne hp.2.1 (Ne.symm hz))).2.2.1.symm
    · intro p hp
      by_cases hz : p.2=0
      · rw [P5a288.exteriorQ4,ite_eq_left hz]
        simpa only [← hz] using (hboundary p.1 hp.1).2.2.2.symm
      · rw [P5a288.exteriorQ4,ite_eq_right hz,hEnergy p hp]
        exact (hmatch p hp (lt_of_le_of_ne hp.2.1 (Ne.symm hz))).2.2.2.symm

end CriticalCollapse.ExtOwnerD
