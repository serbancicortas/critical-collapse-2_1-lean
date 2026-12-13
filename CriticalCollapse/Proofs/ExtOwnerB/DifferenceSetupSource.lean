module

public import CriticalCollapse.Proofs.ExtOwnerB.FamilySystem
public import CriticalCollapse.Proofs.ExtOwnerB.FamilyEndpoint
public import CriticalCollapse.Proofs.ExtOwnerB.DifferenceSetupAudited

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set P51x289

/-- Graph node difference-bootstrap-setup (source L2196–2204):
all four bootstrap inequalities hold on both data edges for the actual
auxiliary family. The complete difference system, W and endpoint closure
are instantiated internally. Thresholds precede δ, ε and the family. -/
theorem mainPropositionExteriorRegion_differenceBootstrapSetup_source
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H)
    (χ η₁ η₂ η₃ η₄ : ℝ)
    (hχ : 0 < χ) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (_hη₃ : 0 < η₃) (hη₄ : 0 < η₄)
    (hgap₁ : χ+η₁ < Elem.b0c n^2+1)
    (hgap₂ : χ+η₂ < Elem.b0c n^2+1)
    (hgap₄ : χ+η₄ < Elem.b0c n^2+1) :
    ∃ U Vstar : ℝ, 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ a0 δ ε T : ℝ, 0 < δ → δ < ε → ε < -a0 → |a0| ≤ U →
    0 < T → T ≤ Vstar →
    ∀ b : ExteriorBackground k n Λ κ C_H a0,
    ∀ F : ExteriorAuxiliaryFamily b T,
    let D := exteriorAux a0 ε T
    let w := Elem.b0c n^2+1
    let Φ := fun p => F.scalar δ p-F.scalar ε p
    let Δr := fun p => F.radius δ p-F.radius ε p
    let Δℓ := fun p => Real.log (F.lapse δ p)-Real.log (F.lapse ε p)
    ∀ u ∈ Icc a0 (-ε), ∀ V ∈ Icc 0 T, V = 0 ∨ u = -ε → ∀ i ≤ k-1,
      |((partialV D)^[i+1] Δr) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] Δℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
      P51x289.incomingDifferenceEnergy D Φ a0 ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
      P51x289.outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄) := by
  obtain ⟨Caux,Uc,Vstar,hCaux,hUc,hUc1,hV,hV1,hendpoint⟩ :=
    exteriorAuxiliaryFamily_endpointClosure n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨Ue,hUe,hUe1,hedge⟩ :=
    mainPropositionExteriorRegion_differenceBootstrapSetup_of_endpointClosure n k Λ κ C_H
      Caux Caux Caux χ η₁ η₂ η₃ η₄ hχ hη₁ hη₂ hη₄ hgap₁ hgap₂ hgap₄
  refine ⟨min Uc Ue,Vstar,lt_min hUc hUe,(min_le_left _ _).trans hUc1,hV,hV1,?_⟩
  intro a0 δ ε T hδ hδε hεin haU hT hTV b F
  have hε : 0 < ε := hδ.trans hδε
  have ha : a0 < -ε := by linarith
  have hδin : δ < -a0 := hδε.trans hεin
  have hcδ := hendpoint a0 δ T hδ hδin (haU.trans (min_le_left _ _)) hT hTV b F
  have hcε := hendpoint a0 ε T hε hεin (haU.trans (min_le_left _ _)) hT hTV b F
  exact hedge a0 δ ε T hδ hδε hε ha (haU.trans (min_le_right _ _)) hT (hTV.trans hV1)
    b (F.lapse δ) (F.radius δ) (F.scalar δ) (F.lapse ε) (F.radius ε) (F.scalar ε)
    (F.solution δ hδ hδin) (F.solution ε hε hεin)
    (exteriorAuxiliaryFamily_differenceSystem b F hδ hδε hεin hT)
    (fun u hu V hV i hi => ⟨(hcδ.2 u hu V hV i hi).2.1,(hcδ.2 u hu V hV i hi).1⟩)
    (fun u hu V hV i hi => ⟨(hcε.2 u hu V hV i hi).2.1,(hcε.2 u hu V hV i hi).1⟩)
    hcδ

end CriticalCollapse.ExtOwnerB
