module

public import CriticalCollapse.Proofs.P5a288.Pointwise
public import CriticalCollapse.Proofs.P5a288.Energies
public import CriticalCollapse.Proofs.Bt233.Development
public import CriticalCollapse.Proofs.Fb241.Full
public import CriticalCollapse.Proofs.P5a288.PositiveCone

@[expose] public section
namespace CriticalCollapse.P5a288
open Set

/-- Graph node P:main-proposition-auxiliary-exterior-region#pointwise-dv-phi-low
(source L2131–2134): under precisely H3 and A4 on the exterior rectangle,
the low scalar jets differ from the background jets by O(V|u|^((i+1)w)).
The explicit coefficient C+1+(k+1)C_H is fixed before epsilon and all
endpoints, fields and points. The auxiliary carrier and the background
solution supply all edge jets and all differentiation facts. -/
theorem mainPropositionAuxiliaryExteriorRegion_pointwiseDvPhiLow_of_a4
    (n k : ℕ) (C_H C : ℝ) (hCH : 0 ≤ C_H) (hC : 0 ≤ C)
    {Λ uIn ε T S : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ} {y : ℝ → ℝ}
    (hε : 0 < ε) (hεin : ε < -uIn) (huIn : |uIn| ≤ 1)
    (hT : 0 < T) (hT1 : T ≤ 1) (hS : 0 < S)
    (hs : IsDoubleNullSolution k Λ (Icc uIn (-ε) ×ˢ Icc (-S) 0) Ω2 r φ)
    (h3 : ∀ u ∈ Icc uIn (-ε), ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[j] φ) (u,0)| ≤
        C_H*|u|^((j:ℝ)*(Elem.b0c n^2+1)))
    (hy : ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T))
    (hy0 : y 0 = r (-ε,0))
    (hy1 : derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε r 1)
    (m : Data223.AuxiliaryDevelopment k Λ uIn ε T S Ω2 r φ y)
    (hfull : Icc uIn (-ε) ×ˢ Icc 0 T ⊆ m.domain)
    (hA4 : ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      exteriorEnergyV m.domain
        (Ren227.renormalizedScalarField k (Icc uIn (-ε) ×ˢ Icc (-S) 0) φ m.scalar)
        (-ε) i (u,V) ≤ C*V^2*|u|^(2*((i:ℝ)+1)*(Elem.b0c n^2+1))) :
    ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV m.domain)^[i] m.scalar) (u,V) -
        ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[i] φ) (u,0)| ≤
          (C+1+(k+1)*C_H)*V*|u|^(((i:ℝ)+1)*(Elem.b0c n^2+1)) := by
  let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
  let c := fun j u => ((partialV B)^[j] φ) (u,0)
  have hab : uIn < -ε := by linarith
  have htrace := Bt233.development_traces hs hS hy0 m
  have hr0 : ∀ u ∈ Icc uIn (-ε), 0 < r (u,0) := by
    intro u hu
    rw [← (htrace.1 u hu).1]
    exact m.positive (u,0) (m.contains (Or.inr ⟨hu,rfl⟩)) (by simp)
  have hren := renormalizedField_of_positiveCone hε hεin hT hS hs hr0 hy hy0 hy1 m
  have hc := hren.1
  have hDI : m.domain ⊆ Icc uIn (-ε) ×ˢ (univ : Set ℝ) :=
    fun p hp => ⟨(m.sub hp).1,mem_univ _⟩
  have heq : Ren227.renormalizedScalarField k B φ m.scalar =
      fun p => m.scalar p - Ren227.taylorVPart k c 0 p := by
    funext p
    rw [Ren227.taylorVPart_eq]
    rfl
  have hjets : ∀ u ∈ Icc uIn (-ε), ∀ j ≤ k,
      ((partialV m.domain)^[j] m.scalar) (u,0) = c j u := by
    intro u hu j hj
    have hz := (hren.2.2 u hu).2 j hj
    rw [heq, Ren227.iterate_partialV_sub_taylor hDI m.solution.2.1
      m.solution.2.2.2.2.1 c hc hj (show (u,0) ∈ m.domain from m.contains (Or.inr ⟨hu,rfl⟩))] at hz
    dsimp only at hz
    rw [Ren227.taylorVPart_zero k c hj u] at hz
    exact sub_eq_zero.mp hz
  have hf : ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      (∫ t in 0..V, (((partialV m.domain)^[i+1]
        (fun p => m.scalar p - Ren227.taylorVPart k c 0 p)) (u,t))^2) ≤
        C*V^2*|u|^(2*((i:ℝ)+1)*(Elem.b0c n^2+1)) := by
    intro u hu V hV i hi
    rw [← heq]
    exact (outgoing_flux_le_energyV m.domain _ hu.2 hV.1 i).trans (hA4 u hu V hV i hi)
  have hout := pointwise_scalarJets_of_flux c hT hT1
    (by positivity : 0 ≤ Elem.b0c n^2+1) hCH hC m.solution.2.1 hDI hfull
    m.solution.2.2.2.2.1 hc h3 hjets hf
  intro u hu V hV i hi
  have hu0 : u < 0 := by linarith [hu.2]
  have huIn0 : uIn < 0 := by linarith
  have hu1 : |u| ≤ 1 := by
    rw [abs_of_neg hu0]
    rw [abs_of_neg huIn0] at huIn
    linarith [hu.1]
  exact hout u hu (abs_pos.mpr hu0.ne) hu1 V hV i (by have := hs.1; omega)

/-- Graph node P:main-proposition-auxiliary-exterior-region#pointwise-dv-phi-low
(source L2131–2134): conditional node export from the complete bootstrap
closure conclusion, stated directly including original A1–A4, their w-endpoint
versions and F. No projection of the open predecessor is silently assumed. -/
theorem mainPropositionAuxiliaryExteriorRegion_pointwiseDvPhiLow_of_inputs
    (n k : ℕ) (C_H C : ℝ) (hCH : 0 ≤ C_H) (hC : 0 ≤ C)
    {Λ uIn ε T S δ₁ δ₂ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ} {y : ℝ → ℝ}
    (hε : 0 < ε) (hεin : ε < -uIn) (huIn : |uIn| ≤ 1)
    (hT : 0 < T) (hT1 : T ≤ 1) (hS : 0 < S)
    (hs : IsDoubleNullSolution k Λ (Icc uIn (-ε) ×ˢ Icc (-S) 0) Ω2 r φ)
    (h3 : ∀ u ∈ Icc uIn (-ε), ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[j] φ) (u,0)| ≤
        C_H*|u|^((j:ℝ)*(Elem.b0c n^2+1)))
    (hy : ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T))
    (hy0 : y 0 = r (-ε,0))
    (hy1 : derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε r 1)
    (m : Data223.AuxiliaryDevelopment k Λ uIn ε T S Ω2 r φ y)
    (bootstrapClosure :
      (Icc uIn (-ε) ×ˢ Icc 0 T ⊆ m.domain) ∧
      (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        |((partialV m.domain)^[i+1] m.radius) (u,V) -
          ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[i+1] r) (u,0)| ≤
            V*|u|^(((i:ℝ)+1)*(Elem.b0c n^2+1)+1+δ₁) ∧
        |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V) -
          ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[i] (fun p => Real.log (Ω2 p))) (u,0)| ≤
            V*|u|^((i:ℝ)*(Elem.b0c n^2+1)+δ₂) ∧
        exteriorFluxU m.domain
          (Ren227.renormalizedScalarField k (Icc uIn (-ε) ×ˢ Icc (-S) 0) φ m.scalar)
          (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*(Elem.b0c n^2+1)) ∧
        exteriorEnergyV m.domain
          (Ren227.renormalizedScalarField k (Icc uIn (-ε) ×ˢ Icc (-S) 0) φ m.scalar)
          (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*(Elem.b0c n^2+1))) ∧
      (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        |((partialV m.domain)^[i+1] m.radius) (u,V) -
          ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[i+1] r) (u,0)| ≤
            C*V*|u|^(((i:ℝ)+2)*(Elem.b0c n^2+1)+1) ∧
        |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V) -
          ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[i] (fun p => Real.log (Ω2 p))) (u,0)| ≤
            C*V*|u|^(((i:ℝ)+1)*(Elem.b0c n^2+1)) ∧
        exteriorFluxU m.domain
          (Ren227.renormalizedScalarField k (Icc uIn (-ε) ×ˢ Icc (-S) 0) φ m.scalar)
          (-ε) i (u,V) ≤ C*V^2*|u|^(2*((i:ℝ)+1)*(Elem.b0c n^2+1)) ∧
        exteriorEnergyV m.domain
          (Ren227.renormalizedScalarField k (Icc uIn (-ε) ×ˢ Icc (-S) 0) φ m.scalar)
          (-ε) i (u,V) ≤ C*V^2*|u|^(2*((i:ℝ)+1)*(Elem.b0c n^2+1)) ∧
        |Cm232.renormalizedForcing {v | (v,V) ∈ m.domain} m.domain m.radius
          (Ren227.renormalizedScalarField k (Icc uIn (-ε) ×ˢ Icc (-S) 0) φ m.scalar)
          i (u,V)| ≤ C*V*|u|^(((i:ℝ)+2)*(Elem.b0c n^2+1)-1))) :
    ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV m.domain)^[i] m.scalar) (u,V) -
        ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[i] φ) (u,0)| ≤
          (C+1+(k+1)*C_H)*V*|u|^(((i:ℝ)+1)*(Elem.b0c n^2+1)) := by
  apply mainPropositionAuxiliaryExteriorRegion_pointwiseDvPhiLow_of_a4 n k C_H C hCH hC
    hε hεin huIn hT hT1 hS hs h3 hy hy0 hy1 m bootstrapClosure.1
  intro u hu V hV i hi
  exact (bootstrapClosure.2.2 u hu V hV i hi).2.2.2.1

end CriticalCollapse.P5a288
