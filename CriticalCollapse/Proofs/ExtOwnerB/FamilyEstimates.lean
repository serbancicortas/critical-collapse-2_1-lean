module

public import CriticalCollapse.Proofs.ExtOwnerC.FamilyBounds
public import CriticalCollapse.Proofs.ExtOwnerC.FamilyBootstrap

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set P51x289 P5a288

/-- Auxiliary family estimates used by P5IMP-DA1–DA4 (source
L2062–2072,L2131–2161): instantiate the complete closure and every
pointwise predecessor internally. Constants and thresholds precede
all domains, fields and auxiliary parameters. -/
theorem exteriorAuxiliaryFamily_bounds
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ A C L R U Vstar : ℝ, 0 < A ∧ 0 < C ∧ 0 < L ∧ 0 < R ∧ 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ a ε T : ℝ, 0 < ε → ε < -a → |a| ≤ U →
    0 < T → T ≤ Vstar →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    let w := Elem.b0c n^2+1
    let D := exteriorAux a ε T
    (∀ p ∈ D,
      |partialV D (F.radius ε) p-(κ/2)*|p.1|^(w+1)| ≤ A*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      |F.radius ε p+p.1/2| ≤ A*|p.1|^(w+1) ∧
      |p.1|/4 ≤ F.radius ε p ∧ F.radius ε p ≤ |p.1| ∧
      (∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] (F.radius ε)) p| ≤ A*|p.1|^(((i:ℝ)+1)*w+1) ∧
        |((partialV D)^[i] (F.radius ε)) p-((partialV B.domain)^[i] B.radius) (p.1,0)| ≤
          A*p.2*|p.1|^(((i:ℝ)+1)*w+1)) ∧
      (A⁻¹*|p.1|^(w-1) ≤ F.lapse ε p ∧ F.lapse ε p ≤ A*|p.1|^(w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j+1 ≤ k →
        |((partialV D)^[j] (fun q => Real.log (F.lapse ε q))) p| ≤ A*|p.1|^((j:ℝ)*w)) ∧
      |partialU D (F.radius ε) p+1/2| ≤ A*|p.1|^w ∧
      (∀ i : ℕ, i+1 ≤ k →
        |partialU D ((partialV D)^[i] (F.radius ε)) p-
          partialU B.domain ((partialV B.domain)^[i] B.radius) (p.1,0)| ≤ A*p.2*|p.1|^(((i:ℝ)+1)*w))) ∧
    (∀ p ∈ D, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i] (F.scalar ε)) p-((partialV B.domain)^[i] B.scalar) (p.1,0)| ≤
        C*p.2*|p.1|^(((i:ℝ)+1)*w) ∧
      |partialU D ((partialV D)^[i] (F.scalar ε)) p-
        partialU B.domain ((partialV B.domain)^[i] B.scalar) (p.1,0)| ≤
          C*p.2*|p.1|^(((i:ℝ)+1)*w-1)) ∧
    (∀ p ∈ D,
      |2*Cm232.mixedV (Icc a (-ε)) D k (F.scalar ε) p+
        partialU D (F.radius ε) p/F.radius ε p*((partialV D)^[k] (F.scalar ε)) p| ≤
          C*|p.1|^((k:ℝ)*w-1) ∧
      |((partialV D)^[k] (F.scalar ε)) p| ≤ C*|p.1|^((k:ℝ)*w)) ∧
    (∀ p ∈ D, |((partialV D)^[k] (fun q => Real.log (F.lapse ε q))) p| ≤ L*|p.1|^((k:ℝ)*w)) ∧
    (∀ p ∈ D, |((partialV D)^[k+1] (F.radius ε)) p| ≤ R*|p.1|^(((k:ℝ)+1)*w+1)) := by
  obtain ⟨A,C,L,R,Up,hA,hC,hL,hR,hUp,hUp1,hbounds⟩ :=
    ExtOwnerC.exteriorAuxiliaryFamily_bounds_of_bootstrap n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨Cw,hCw,hclosure⟩ :=
    ExtOwnerC.exteriorAuxiliaryFamily_bootstrapClosure n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨hδ₁,hδ₁₂,hδ₂⟩ := Bt233.bootstrap_exponents n hn
  obtain ⟨Uc,Vstar,hUc,hUc1,hV,hV1,hclosed⟩ :=
    hclosure _ _ hδ₁ hδ₁₂ hδ₂
  refine ⟨A,C,L,R,min Up Uc,Vstar,hA,hC,hL,hR,lt_min hUp hUc,
    (min_le_left _ _).trans hUp1,hV,hV1,?_⟩
  intro a ε T hε hεin haU hT hTV B F
  have hb := hbounds a ε T Cw _ _ hε hεin (haU.trans (min_le_left _ _)) hT
    (hTV.trans hV1) hδ₁ hδ₁₂ hδ₂ B F
    (hclosed a ε T hε hεin (haU.trans (min_le_right _ _)) hT hTV B F)

  refine ⟨?_,hb.2⟩
  intro p hp
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,_⟩ := hb.1 p hp
  exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩

end CriticalCollapse.ExtOwnerB
