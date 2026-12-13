module

public import CriticalCollapse.Proofs.ExtOwnerD.GeneralBootstrapImprovement
public import CriticalCollapse.Proofs.ExtOwnerD.DomainCoefficients
public import CriticalCollapse.Proofs.ExtOwnerA.Restriction

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set P5a288

/-- Graph node P52P, BS2 restriction step:
the four improvements hold for the actual development derivatives on
every nondegenerate included past rectangle. All Taylor coefficients,
energies and data jets are restricted internally, in the within-domain
convention, from the complete source boundary and outgoing estimates. -/
theorem generalized_domain_improvement (k : ℕ) (Λ β δ₁ δ₂ C_H C_L : ℝ)
    (hk : 2 ≤ k) (hβ : 1 ≤ β) (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ < δ₂)
    (hδ₂ : δ₂ < β) (hCH : 1 ≤ C_H) (hCL : 1 ≤ C_L) :
    ∃ U : ℝ, 0 < U ∧ U ≤ 1 ∧
    ∀ (a b T : ℝ) (Ω r φ : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)),
    a < b → b < 0 → |a| ≤ U → 0 < T → T ≤ 1 →
    (∃ O, IsOpen O ∧ D=O ∩ (Icc a b ×ˢ Icc 0 T)) →
    Geom.IsBPast (Icc a b ×ˢ Icc 0 T) D → Geom.dataR a b 0 T ⊆ D →
    let c := fun j u => ((partialV D)^[j] φ) (u,0)
    let ψ := fun p => φ p-Ren227.taylorVPart k c 0 p
    IsDoubleNullSolution k Λ D Ω r φ → (∀ p ∈ D, 0 < r p) →
    (∀ u ∈ Icc a b,
      |partialU D φ (u,0)| ≤ C_H*|u|⁻¹ ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] φ) (u,0)| ≤ C_H*|u|^((j:ℝ)*β)) ∧
      (C_H⁻¹*|u| ≤ r (u,0) ∧ r (u,0) ≤ C_H*|u|) ∧
      (C_H⁻¹ ≤ -partialU D r (u,0) ∧ -partialU D r (u,0) ≤ C_H) ∧
      (C_H⁻¹*|u|^(β+1) ≤ partialV D r (u,0) ∧ partialV D r (u,0) ≤ C_H*|u|^(β+1)) ∧
      (∀ i : ℕ, 2 ≤ i → i ≤ k+1 → |((partialV D)^[i] r) (u,0)| ≤ C_H*|u|^((i:ℝ)*β+1)) ∧
      (C_H⁻¹*|u|^(β-1) ≤ Ω (u,0) ∧ Ω (u,0) ≤ C_H*|u|^(β-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun p => Real.log (Ω p))) (u,0)| ≤ C_H*|u|^((j:ℝ)*β))) →
    (∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV D)^[j] ψ) (b,V)| ≤ C_L*V^(k+1-j)*|b|^(((k:ℝ)+1)*β)) →
    (∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i] (fun p => Real.log (Ω p))) (b,V)-
        ((partialV D)^[i] (fun p => Real.log (Ω p))) (b,0)| ≤ C_L*V*|b|^(((i:ℝ)+1)*β)) →
    ∀ a' t : ℝ, a ≤ a' → a' < b → 0 < t → t ≤ T →
    Icc a' b ×ˢ Icc 0 t ⊆ D →
    (∀ u ∈ Icc a' b, ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV D)^[i+1] r) (u,V)-((partialV D)^[i+1] r) (u,0)| ≤ V*|u|^(((i:ℝ)+1)*β+1+δ₁) ∧
      |((partialV D)^[i] (fun p => Real.log (Ω p))) (u,V)-
        ((partialV D)^[i] (fun p => Real.log (Ω p))) (u,0)| ≤ V*|u|^((i:ℝ)*β+δ₂) ∧
      exteriorFluxU D ψ b i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*β) ∧
      exteriorEnergyV D ψ b i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*β)) →
    (∀ u ∈ Icc a' b, ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV D)^[i+1] r) (u,V)-((partialV D)^[i+1] r) (u,0)| ≤ (1/2:ℝ)*V*|u|^(((i:ℝ)+1)*β+1+δ₁) ∧
      |((partialV D)^[i] (fun p => Real.log (Ω p))) (u,V)-
        ((partialV D)^[i] (fun p => Real.log (Ω p))) (u,0)| ≤ (1/2:ℝ)*V*|u|^((i:ℝ)*β+δ₂) ∧
      exteriorFluxU D ψ b i (u,V) ≤ (1/2:ℝ)*V^2*|u|^(2*((i:ℝ)+1)*β) ∧
      exteriorEnergyV D ψ b i (u,V) ≤ (1/2:ℝ)*V^2*|u|^(2*((i:ℝ)+1)*β)) := by
  obtain ⟨U,hU,hU1,himprove⟩ := generalized_bootstrap_improvement k Λ β δ₁ δ₂ C_H C_L
    hk hβ hδ₁ hδ₁₂ hδ₂ hCH hCL
  refine ⟨U,hU,hU1,?_⟩
  intro a b T Ω r φ D hab hb haU hT hT1 hrel hpast hdata
  dsimp only
  intro hs hrpos hB hL1 hL2 a' t haa hab' ht htT hQD hboot
  let Q := Icc a' b ×ˢ Icc 0 t
  let c := fun j u => ((partialV D)^[j] φ) (u,0)
  let ψ := fun p => φ p-Ren227.taylorVPart k c 0 p
  let cQ := fun j u => ((partialV Q)^[j] φ) (u,0)
  let ψQ := fun p => φ p-Ren227.taylorVPart k cQ 0 p
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hab').prod (uniqueDiffOn_Icc ht)
  have hAI : Icc a' b ⊆ Icc a b := Icc_subset_Icc haa le_rfl
  have hVJ : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl htT
  have h0 : (0:ℝ) ∈ Icc 0 t := ⟨le_rfl,ht.le⟩
  have hDI : D ⊆ Icc a b ×ˢ (univ : Set ℝ) := fun p hp => ⟨(hpast.1 hp).1,mem_univ _⟩
  have hc := domain_scalar_coefficients_differentiable hab hT hrel
    (fun u hu => hdata (Or.inr ⟨hu,rfl⟩)) hs hrpos
  have hRes := remainderJets_restrict ht hAI hDI hQD hQ hs.2.1 hs.2.2.2.2.1 hc
  have hE := remainder_energies_restrict ht haa hDI hQD hQ hs.2.1 hs.2.2.2.2.1 hc
  have hR (j : ℕ) (hj : j ≤ k+1) : EqOn ((partialV Q)^[j] r) ((partialV D)^[j] r) Q :=
    Ren227.iterate_partialV_subset hQD hQ hs.2.1 hs.2.2.2.1 hj
  have hφ (j : ℕ) (hj : j ≤ k) : EqOn ((partialV Q)^[j] φ) ((partialV D)^[j] φ) Q :=
    Ren227.iterate_partialV_subset hQD hQ hs.2.1 hs.2.2.2.2.1 hj
  have hl := hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hO (j : ℕ) (hj : j ≤ k) : EqOn ((partialV Q)^[j] (fun p => Real.log (Ω p)))
      ((partialV D)^[j] (fun p => Real.log (Ω p))) Q :=
    Ren227.iterate_partialV_subset hQD hQ hs.2.1 hl hj
  have hφU (u : ℝ) (hu : u ∈ Icc a' b) : partialU Q φ (u,0) = partialU D φ (u,0) :=
    Model2.partialU_subset hQD hQ ⟨hu,h0⟩
      (hs.2.2.2.2.1.differentiableOn (by exact_mod_cast (show k ≠ 0 by omega)) (u,0) (hQD ⟨hu,h0⟩))
  have hrU (u : ℝ) (hu : u ∈ Icc a' b) : partialU Q r (u,0) = partialU D r (u,0) :=
    Model2.partialU_subset hQD hQ ⟨hu,h0⟩
      (hs.2.2.2.1.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega)) (u,0) (hQD ⟨hu,h0⟩))
  have ha'U : |a'| ≤ U := by
    have ha0 := hab.trans hb
    have ha'0 := hab'.trans hb
    rw [abs_of_neg ha0] at haU
    rw [abs_of_neg ha'0]
    linarith
  have hi := himprove a' b t Ω r φ hab' hb ha'U ht (htT.trans hT1)
    (Model2.isDoubleNullSolution_mono hs hQD hQ)
    (by
      intro u hu
      obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := hB u (hAI hu)
      refine ⟨?_,?_,h3,?_,?_,?_,h7,?_⟩
      · rw [hφU u hu]; exact h1
      · intro j hj hjk
        rw [hφ j hjk (show (u,0) ∈ Q from ⟨hu,h0⟩)]; exact h2 j hj hjk
      · rw [hrU u hu]; exact h4
      · have he := hR 1 (by omega) (show (u,0) ∈ Q from ⟨hu,h0⟩)
        simp only [Function.iterate_one] at he
        rw [he]; exact h5
      · intro j hj hjk
        rw [hR j hjk (show (u,0) ∈ Q from ⟨hu,h0⟩)]; exact h6 j hj hjk
      · intro j hj hjk
        rw [hO j hjk (show (u,0) ∈ Q from ⟨hu,h0⟩)]; exact h8 j hj hjk)
    (by
      intro V hV j hj hjk
      rw [hRes.2.1 j hjk (show (b,V) ∈ Q from ⟨⟨hab'.le,le_rfl⟩,hV⟩)]
      exact hL1 V (hVJ hV) j hj hjk)
    (by
      intro V hV i hi
      rw [hO i (by omega) (show (b,V) ∈ Q from ⟨⟨hab'.le,le_rfl⟩,hV⟩),
        hO i (by omega) (show (b,0) ∈ Q from ⟨⟨hab'.le,le_rfl⟩,h0⟩)]
      exact hL2 V (hVJ hV) i hi)
    (by
      intro u hu V hV i hi
      rw [hR (i+1) (by omega) ⟨hu,hV⟩,hR (i+1) (by omega) ⟨hu,h0⟩,
        hO i (by omega) ⟨hu,hV⟩,hO i (by omega) ⟨hu,h0⟩,
        (hE i (by omega) (u,V) ⟨hu,hV⟩).1,(hE i (by omega) (u,V) ⟨hu,hV⟩).2]
      exact hboot u hu V hV i hi)
  intro u hu V hV i hi'
  have hh := hi u hu V hV i hi'
  rw [hR (i+1) (by omega) ⟨hu,hV⟩,hR (i+1) (by omega) ⟨hu,h0⟩,
    hO i (by omega) ⟨hu,hV⟩,hO i (by omega) ⟨hu,h0⟩,
    (hE i (by omega) (u,V) ⟨hu,hV⟩).1,(hE i (by omega) (u,V) ⟨hu,hV⟩).2] at hh
  exact hh

end CriticalCollapse.ExtOwnerD
