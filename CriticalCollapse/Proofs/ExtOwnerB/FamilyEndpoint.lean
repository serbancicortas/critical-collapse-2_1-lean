module

public import CriticalCollapse.Proofs.ExtOwnerC.FamilyBootstrap

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set P51x289

/-- Full five-clause endpoint auxiliary closure (source L2126),
instantiated on the actual family with its original rectangle and forcing.
The coefficient precedes all auxiliary parameters and background fields. -/
theorem exteriorAuxiliaryFamily_endpointClosure
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ Caux U Vstar : ℝ, 0 < Caux ∧ 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ a ε T : ℝ, 0 < ε → ε < -a → |a| ≤ U → 0 < T → T ≤ Vstar →
    ∀ b : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily b T,
    let D := exteriorAux a ε T
    let w := Elem.b0c n^2+1
    let ψ := Ren227.renormalizedScalarField k b.domain b.scalar (F.scalar ε)
 D ⊆ D ∧
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        |((partialV D)^[i+1] (F.radius ε)) (u,V)-((partialV b.domain)^[i+1] b.radius) (u,0)| ≤ Caux*V*|u|^(((i:ℝ)+2)*w+1) ∧
        |((partialV D)^[i] (fun p => Real.log ((F.lapse ε) p))) (u,V)-
          ((partialV b.domain)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ Caux*V*|u|^(((i:ℝ)+1)*w) ∧
        P5a288.exteriorFluxU D ψ (-ε) i (u,V) ≤ Caux*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        P5a288.exteriorEnergyV D ψ (-ε) i (u,V) ≤ Caux*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        |Cm232.renormalizedForcing {v | (v,V) ∈ D} D (F.radius ε) ψ i (u,V)| ≤
          Caux*V*|u|^(((i:ℝ)+2)*w-1)) := by
  obtain ⟨Caux,hCaux,hclosure⟩ :=
    ExtOwnerC.exteriorAuxiliaryFamily_bootstrapClosure n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨hδ₁,hδ₁₂,hδ₂⟩ := Bt233.bootstrap_exponents n hn
  obtain ⟨U,Vstar,hU,hU1,hV,hV1,hclosed⟩ := hclosure _ _ hδ₁ hδ₁₂ hδ₂
  refine ⟨Caux,U,Vstar,hCaux,hU,hU1,hV,hV1,?_⟩
  intro a ε T hε hεin haU hT hTV b F
  dsimp only
  have hc := hclosed a ε T hε hεin haU hT hTV b F
  refine ⟨Subset.rfl,?_⟩
  intro u hu V hV i hi
  have hh := hc.2.2 u hu V hV i (by omega)
  have hs : {v | (v,V) ∈ exteriorAux a ε T} = Icc a (-ε) := by
    ext v
    simp only [exteriorAux,mem_ofPred_eq,mem_prod,and_iff_left hV]
  rw [hs]
  exact hh

end CriticalCollapse.ExtOwnerB
