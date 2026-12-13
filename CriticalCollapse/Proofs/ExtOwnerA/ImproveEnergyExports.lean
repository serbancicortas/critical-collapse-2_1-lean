module

public import CriticalCollapse.Proofs.ExtOwnerA.ImproveEnergy

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set P5a288

/-- Graph node P5IMP-A4: I4 and its SM52 consequence, with every source
analytic predecessor instantiated internally. -/
theorem p5impA4 (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
    (Λ κ C_H : ℝ) (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ C U : ℝ, 0 < C ∧ 0 < U ∧ U ≤ 1/2 ∧
    ∀ (uIn ε T S : ℝ), 0 < ε → ε < -uIn → |uIn| ≤ U →
    0 < T → T ≤ 1 → 0 < S →
    ∀ b : ExteriorCharacteristicData n k Λ κ C_H uIn ε S,
    ∀ y : ℝ → ℝ, ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) →
    y 0 = b.radius (-ε,0) →
    derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε b.radius 1 →
    ∀ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S b.lapse b.radius b.scalar y,
    ∀ δ₁ δ₂ : ℝ, 1 < δ₁ → δ₁ < δ₂ → δ₂ < Elem.b0c n^2+1 →
    ∀ a ∈ Icc uIn (-ε), ∀ t ∈ Icc 0 T,
    let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
    let w := Elem.b0c n^2+1
    let ψ := Ren227.renormalizedScalarField k B b.scalar m.scalar
    Icc a (-ε) ×ˢ Icc 0 t ⊆ m.domain →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤
        V*|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
      |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
        ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ V*|u|^((i:ℝ)*w+δ₂) ∧
      exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w) ∧
      exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w)) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ C*V^3*|u|^(2*((i:ℝ)+1)*w+2*δ₁)) ∧
    (C*T*|uIn|^(2*δ₁) ≤ 1/2 →
      ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
        exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ (1/2:ℝ)*V^2*|u|^(2*((i:ℝ)+1)*w)) := by
  obtain ⟨C,U,hC,hU,hU1,hbound⟩ := p5impA3A4 n k hn hk Λ κ C_H hΛ hκ hCH
  refine ⟨C,U,hC,hU,hU1,?_⟩
  intro uIn ε T S hε hεin huIn hT hT1 hS b y hy hy0 hy1 m δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ a ha t ht
  dsimp only
  intro hrect hboot
  have he := hbound uIn ε T S hε hεin huIn hT hT1 hS b y hy hy0 hy1 m
    δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ a ha t ht hrect hboot
  exact ⟨(fun u hu V hV i hi => (he.1 u hu V hV i hi).1),he.2.1⟩

/-- Source energy improvement export, including its SM52 consequence. -/
theorem mainPropositionAuxiliaryExteriorRegion_improveA4 (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
    (Λ κ C_H : ℝ) (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ C U : ℝ, 0 < C ∧ 0 < U ∧ U ≤ 1/2 ∧
    ∀ (uIn ε T S : ℝ), 0 < ε → ε < -uIn → |uIn| ≤ U →
    0 < T → T ≤ 1 → 0 < S →
    ∀ b : ExteriorCharacteristicData n k Λ κ C_H uIn ε S,
    ∀ y : ℝ → ℝ, ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) →
    y 0 = b.radius (-ε,0) →
    derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε b.radius 1 →
    ∀ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S b.lapse b.radius b.scalar y,
    ∀ δ₁ δ₂ : ℝ, 1 < δ₁ → δ₁ < δ₂ → δ₂ < Elem.b0c n^2+1 →
    ∀ a ∈ Icc uIn (-ε), ∀ t ∈ Icc 0 T,
    let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
    let w := Elem.b0c n^2+1
    let ψ := Ren227.renormalizedScalarField k B b.scalar m.scalar
    Icc a (-ε) ×ˢ Icc 0 t ⊆ m.domain →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤
        V*|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
      |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
        ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ V*|u|^((i:ℝ)*w+δ₂) ∧
      exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w) ∧
      exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w)) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ C*V^3*|u|^(2*((i:ℝ)+1)*w+2*δ₁)) ∧
    (C*T*|uIn|^(2*δ₁) ≤ 1/2 →
      ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
        exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ (1/2:ℝ)*V^2*|u|^(2*((i:ℝ)+1)*w)) := by
  exact p5impA4 n k hn hk Λ κ C_H hΛ hκ hCH

/-- Source energy improvement export, including its SM52 consequence. -/
theorem p5impA3 (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
    (Λ κ C_H : ℝ) (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ C U : ℝ, 0 < C ∧ 0 < U ∧ U ≤ 1/2 ∧
    ∀ (uIn ε T S : ℝ), 0 < ε → ε < -uIn → |uIn| ≤ U →
    0 < T → T ≤ 1 → 0 < S →
    ∀ b : ExteriorCharacteristicData n k Λ κ C_H uIn ε S,
    ∀ y : ℝ → ℝ, ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) →
    y 0 = b.radius (-ε,0) →
    derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε b.radius 1 →
    ∀ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S b.lapse b.radius b.scalar y,
    ∀ δ₁ δ₂ : ℝ, 1 < δ₁ → δ₁ < δ₂ → δ₂ < Elem.b0c n^2+1 →
    ∀ a ∈ Icc uIn (-ε), ∀ t ∈ Icc 0 T,
    let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
    let w := Elem.b0c n^2+1
    let ψ := Ren227.renormalizedScalarField k B b.scalar m.scalar
    Icc a (-ε) ×ˢ Icc 0 t ⊆ m.domain →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤
        V*|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
      |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
        ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ V*|u|^((i:ℝ)*w+δ₂) ∧
      exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w) ∧
      exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w)) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ C*V^3*|u|^(2*((i:ℝ)+1)*w+δ₁)) ∧
    (C*T*|uIn|^(δ₁) ≤ 1/2 →
      ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
        exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ (1/2:ℝ)*V^2*|u|^(2*((i:ℝ)+1)*w)) := by
  obtain ⟨C,U,hC,hU,hU1,hbound⟩ := p5impA3A4 n k hn hk Λ κ C_H hΛ hκ hCH
  refine ⟨C,U,hC,hU,hU1,?_⟩
  intro uIn ε T S hε hεin huIn hT hT1 hS b y hy hy0 hy1 m δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ a ha t ht
  dsimp only
  intro hrect hboot
  have he := hbound uIn ε T S hε hεin huIn hT hT1 hS b y hy hy0 hy1 m
    δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ a ha t ht hrect hboot
  exact ⟨(fun u hu V hV i hi => (he.1 u hu V hV i hi).2),he.2.2⟩

/-- Source energy improvement export, including its SM52 consequence. -/
theorem mainPropositionAuxiliaryExteriorRegion_improveA3 (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
    (Λ κ C_H : ℝ) (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ C U : ℝ, 0 < C ∧ 0 < U ∧ U ≤ 1/2 ∧
    ∀ (uIn ε T S : ℝ), 0 < ε → ε < -uIn → |uIn| ≤ U →
    0 < T → T ≤ 1 → 0 < S →
    ∀ b : ExteriorCharacteristicData n k Λ κ C_H uIn ε S,
    ∀ y : ℝ → ℝ, ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) →
    y 0 = b.radius (-ε,0) →
    derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε b.radius 1 →
    ∀ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S b.lapse b.radius b.scalar y,
    ∀ δ₁ δ₂ : ℝ, 1 < δ₁ → δ₁ < δ₂ → δ₂ < Elem.b0c n^2+1 →
    ∀ a ∈ Icc uIn (-ε), ∀ t ∈ Icc 0 T,
    let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
    let w := Elem.b0c n^2+1
    let ψ := Ren227.renormalizedScalarField k B b.scalar m.scalar
    Icc a (-ε) ×ˢ Icc 0 t ⊆ m.domain →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤
        V*|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
      |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
        ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ V*|u|^((i:ℝ)*w+δ₂) ∧
      exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w) ∧
      exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w)) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ C*V^(5/2:ℝ)*|u|^(2*((i:ℝ)+1)*w)) ∧
    (C*T*|uIn|^(δ₁) ≤ 1/2 →
      ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
        exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ (1/2:ℝ)*V^2*|u|^(2*((i:ℝ)+1)*w)) := by
  obtain ⟨C,U,hC,hU,hU1,hbound⟩ := p5impA3A4 n k hn hk Λ κ C_H hΛ hκ hCH
  refine ⟨C,U,hC,hU,hU1,?_⟩
  intro uIn ε T S hε hεin huIn hT hT1 hS b y hy hy0 hy1 m δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ a ha t ht
  dsimp only
  intro hrect hboot
  have he := hbound uIn ε T S hε hεin huIn hT hT1 hS b y hy hy0 hy1 m
    δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ a ha t ht hrect hboot
  have hx : ∀ u ∈ Icc a (-ε), 0 < |u| ∧ |u| ≤ |uIn| := by
    intro u hu
    have hu0 : u < 0 := by linarith [hu.2]
    have hui0 : uIn < 0 := by linarith
    refine ⟨abs_pos.mpr hu0.ne,?_⟩
    rw [abs_of_neg hu0,abs_of_neg hui0]
    linarith [ha.1,hu.1]
  exact mainPropositionAuxiliaryExteriorRegion_improveA3_of_inputs n k C hC.le
    (by linarith : 0 ≤ δ₁) ht.2 hT1 hx ((huIn.trans hU1).trans (by norm_num))
    ⟨(fun u hu V hV i hi => (he.1 u hu V hV i hi).2),he.2.2⟩

end CriticalCollapse.ExtOwnerA
