module

public import CriticalCollapse.Proofs.Bt233.Increments
public import CriticalCollapse.Proofs.Bt233.Energy
public import CriticalCollapse.Proofs.Bt233.Smallness
public import CriticalCollapse.Proofs.Bt233.Setup

@[expose] public section
namespace CriticalCollapse.Bt233
open Set

/-- Graph node P:main-proposition-auxiliary-exterior-region#bootstrap-setup
(source L2043–2060): for 1<delta_1<delta_2<c^2+1, all four exterior
bootstrap inequalities hold initially on both characteristic edges with
the better constant one half. The four conclusions are in source order.
The smallness threshold precedes u_in, epsilon, V_0 and the background;
it is uniform in epsilon and in the auxiliary development. Only the
standing background bounds and the D51 radius data are used. The domain
is the actual domain of existence, without exterior continuation. -/
theorem bootstrapSetup_fromCharacteristicData
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
    (κ C_H : ℝ) (hκ : 0 < κ) (hCH : 1 ≤ C_H)
    (δ₁ δ₂ : ℝ) (_hδ₁ : 1 < δ₁) (_hδ₁₂ : δ₁ < δ₂)
    (hδ₂ : δ₂ < Elem.b0c n ^ 2+1) :
    let w := Elem.b0c n ^ 2+1
    ∃ U : ℝ, 0 < U ∧ U ≤ 1 ∧
      ∀ uIn ε : ℝ, 0 < ε → ε < -uIn → -uIn ≤ U →
      ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ S : ℝ, 0 < S →
      ∀ (Λ : ℝ) (Ω2 r φ : ℝ × ℝ → ℝ),
      IsDoubleNullSolution k Λ (Icc uIn (-ε) ×ˢ Icc (-S) 0) Ω2 r φ →
      (∀ p ∈ Icc uIn (-ε) ×ˢ Icc (-S) 0, 0 < r p) →
      |r (-ε,0) - ε/2| ≤ C_H * ε ^ (w+1) →
      |Data223.backgroundJet S ε r 1 - (κ/2) * ε ^ (w+1)| ≤
        C_H * ε ^ (w+1) * ε ^ (2-Elem.b0alpha n) →
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        |Data223.backgroundJet S ε (fun p => Real.log (Ω2 p)) j| ≤
          C_H * ε ^ ((j : ℝ)*w)) →
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        |Data223.backgroundJet S ε φ j| ≤ C_H * ε ^ ((j : ℝ)*w)) →
      ∀ y : ℝ → ℝ, ContDiffOn ℝ (k+1 : ℕ) y (Icc 0 T) →
      y 0 = r (-ε,0) →
      derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε r 1 →
      (∀ V ∈ Icc 0 T,
        derivWithin (derivWithin y (Icc 0 T)) (Icc 0 T) V =
          deriv (Ode.taylorPoly k (Data223.backgroundJet S ε (fun p => Real.log (Ω2 p)))) V *
            derivWithin y (Icc 0 T) V -
          (deriv (Ode.taylorPoly k (Data223.backgroundJet S ε φ)) V)^2 * y V) →
      ∀ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S Ω2 r φ y,
      let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
      let ψ := Ren227.renormalizedScalarField k B φ m.scalar
      ∀ i ≤ k-1, ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
        V = 0 ∨ u = -ε →
        |((partialV m.domain)^[i+1] m.radius) (u,V) -
          ((partialV B)^[i+1] r) (u,0)| ≤
            (1/2 : ℝ) * V * |u| ^ (((i : ℝ)+1)*w+1+δ₁) ∧
        |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V) -
          ((partialV B)^[i] (fun p => Real.log (Ω2 p))) (u,0)| ≤
            (1/2 : ℝ) * V * |u| ^ ((i : ℝ)*w+δ₂) ∧
        (∫ u' in u..(-ε), |u'| *
          (partialU m.domain ((partialV m.domain)^[i] ψ) (u',V))^2) ≤
            (1/2 : ℝ) * V^2 * |u| ^ (2*((i : ℝ)+1)*w) ∧
        (∫ V' in 0..V, (((partialV m.domain)^[i+1] ψ) (u,V'))^2) +
          (∫ u' in u..(-ε), ∫ V' in 0..V,
            |u'|⁻¹ * (((partialV m.domain)^[i+1] ψ) (u',V'))^2) ≤
            (1/2 : ℝ) * V^2 * |u| ^ (2*((i : ℝ)+1)*w) := by
  dsimp only
  obtain ⟨C,U₀,hC,hU₀,hU₀1,hinc⟩ := bootstrap_initialIncrements n k hn hk κ C_H hκ hCH
  obtain ⟨U₁,hU₁,_,habs₁⟩ := bootstrap_increment_absorption
    (_hδ₁₂.trans hδ₂) (C := C)
  obtain ⟨U₂,hU₂,_,habs₂⟩ := bootstrap_increment_absorption hδ₂ (C := C)
  refine ⟨min U₀ (min U₁ U₂), lt_min hU₀ (lt_min hU₁ hU₂),
    (min_le_left _ _).trans hU₀1, ?_⟩
  intro uIn ε hε hεin huIn T hT hT1 S hS Λ Ω2 r φ hs hr h5 h7 hω hφ y hy hy0 hy1 heq m
  have hεU : ε ≤ min U₀ (min U₁ U₂) := hεin.le.trans huIn
  have hεU₀ := hεU.trans (min_le_left _ _)
  have hεU₁ := hεU.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεU₂ := hεU.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hab : uIn < -ε := by linarith
  have hb : -ε ∈ Icc uIn (-ε) := ⟨hab.le,le_rfl⟩
  have hbottom : ∀ u ∈ Icc uIn (-ε), (u,0) ∈ m.domain :=
    fun u hu => m.contains (Or.inr ⟨hu,rfl⟩)
  have hleft : ∀ V ∈ Icc 0 T, (-ε,V) ∈ m.domain :=
    fun V hV => m.contains (Or.inl ⟨rfl,hV⟩)
  have hψ := Ren227.mainPropositionAuxiliaryExteriorRegion_renormalizedFieldDefinition
    hε hεin hT hS hs hr hy hy0 hy1 m
  have hjets := development_bottomJets hεin hT hS hs hr hy hy0 hy1 m
  have hp15 := hinc uIn ε hε hεin hεU₀ T hT hT1 S hS Λ Ω2 r φ hs
    h5 h7 hω hφ y hy hy0 hy1 heq m
  let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
  let ψ := Ren227.renormalizedScalarField k B φ m.scalar
  change ∀ i ≤ k-1, ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, _
  intro i hi u hu V hV hedge
  have he := bootstrap_energies_zero_of_inputs hab hT hbottom hleft hψ.2.1
    (fun t ht => (hψ.2.2 t ht).2) hi hu hV hedge
  refine ⟨?_,?_,?_,?_⟩
  · rcases hedge with rfl | rfl
    · rw [(hjets u hu).1 (i+1) (by omega),sub_self]
      simp
    · have h := habs₁ ε hε hεU₁ (((i : ℝ)+1)*(Elem.b0c n^2+1)+1) V _ hV.1
        (by convert (hp15 i hi V hV).1 using 1; ring)
      simpa only [abs_neg,abs_of_pos hε,add_assoc] using h
  · rcases hedge with rfl | rfl
    · rw [(hjets u hu).2 i (by omega),sub_self]
      simp
    · have h := habs₂ ε hε hεU₂ ((i : ℝ)*(Elem.b0c n^2+1)) V _ hV.1
        (by convert (hp15 i hi V hV).2 using 1; ring)
      simpa only [abs_neg,abs_of_pos hε] using h
  · rw [he.1]
    positivity
  · rw [he.2]
    positivity

end CriticalCollapse.Bt233
