module

public import CriticalCollapse.Proofs.ExtOwnerA.RadiusEndpoint

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set P5a288

/-- Graph node P5IMP-A1 (P51-P52-IMPROVE §2.5, I1 and SM52): the full
radius improvement for the actual auxiliary solution on every source
bootstrap rectangle. The endpoint radius bound is proved internally;
constants precede both deltas, all fields, epsilon and rectangles. -/
theorem p5impA1 (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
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
      |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤
        C*V*|u|^(((i:ℝ)+1)*w+1+δ₂)) ∧
    (C*|uIn|^(δ₂-δ₁) ≤ 1/2 →
      ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
        |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤
          (1/2:ℝ)*V*|u|^(((i:ℝ)+1)*w+1+δ₁)) := by
  obtain ⟨C,U,hC,hU,hU1,hbound⟩ := p5impA1_endpoint n k hn hk Λ κ C_H hΛ hκ hCH
  refine ⟨C,U,hC,hU,hU1,?_⟩
  intro uIn ε T S hε hεin huIn hT hT1 hS b y hy hy0 hy1 m δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ a ha t ht
  dsimp only
  intro hrect hboot
  let w := Elem.b0c n^2+1
  have hh := hbound uIn ε T S hε hεin huIn hT hT1 hS b y hy hy0 hy1 m
    δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ a ha t ht hrect hboot
  have huIn0 : uIn < 0 := by linarith
  have hx (u : ℝ) (hu : u ∈ Icc a (-ε)) : 0 < |u| ∧ |u| ≤ |uIn| ∧ |u| ≤ 1 := by
    have hu0 : u < 0 := by linarith [hu.2]
    have hua : |u| ≤ |uIn| := by rw [abs_of_neg hu0,abs_of_neg huIn0]; linarith [ha.1,hu.1]
    exact ⟨abs_pos.mpr hu0.ne,hua,(hua.trans huIn).trans (hU1.trans (by norm_num))⟩
  have hmain : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV m.domain)^[i+1] m.radius) (u,V)-
        ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[i+1] b.radius) (u,0)| ≤
          C*V*|u|^(((i:ℝ)+1)*w+1+δ₂) := by
    intro u hu V hV i hi
    exact (hh u hu V hV i hi).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (hx u hu).1 (hx u hu).2.2 (by dsimp [w]; linarith))
      (mul_nonneg hC.le hV.1))
  refine ⟨hmain,?_⟩
  intro hsmall u hu V hV i hi
  have hs : C*|u|^(δ₂-δ₁) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg u) (hx u hu).2.1 (by linarith)) hC.le).trans hsmall
  exact p5impA1_absorption (hx u hu).1 hV.1 hs (hmain u hu V hV i hi)

end CriticalCollapse.ExtOwnerA
