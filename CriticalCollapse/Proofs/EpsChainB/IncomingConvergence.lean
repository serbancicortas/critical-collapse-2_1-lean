module

public import CriticalCollapse.Proofs.EpsChainB.BondiFamilies
public import CriticalCollapse.Proofs.BondiConv2.Formulas

@[expose] public section
namespace CriticalCollapse.EpsChainB
open Set Gt36 BondiConv2

/-- Source L.862–864 and GT-36: the scalar field in Bondi coordinates,
using the canonical inverse of (u,v) -> (u,r) on its ORIGINAL domain.
It is used only on the image of that domain. -/
noncomputable def incomingBondiScalar (D : Set (ℝ × ℝ))
    (r φ : ℝ × ℝ → ℝ) (u ρ : ℝ) : ℝ :=
  φ (Function.invFunOn (bondiMap r) D (u,ρ))

/-- Graph node P:region-ii-epsilon-part-1-proposition#c-in-convergence,
source L.2625–2629: the COMPLETE RIIE1-CIN conclusion on the actual epsilon
radius range gives all three explicit incoming radial jets at a common
radius. Both derivative domains are the original Bondi images. The
comparison constant and geometric epsilon cap are fixed before epsilon.
The proof of the repaired background-side radial integral remains with
the named RIIE1-CIN supplier. -/
theorem regionIIEpsilonPart1Proposition_cInConvergence_of_inputs
    (c Λ U E : ℝ) (ε₁ : ℝ → ℝ)
    (rε φε : ℝ → ℝ → ℝ × ℝ → ℝ) (r φ : ℝ → ℝ × ℝ → ℝ)
    (hRIIE1CIN : ∀ uIn ∈ Ico (-U) 0, ∃ C > 0, ∃ εIn > 0,
      ∀ ε ∈ Ioo 0 (min εIn (min E (ε₁ uIn))),
      let D := firstStripDomain c Λ uIn ε
      let DB := regionI c Λ uIn ∪ regionII c Λ uIn
      let JE := fixedUSlice (bondiMap (rε uIn ε) '' D) uIn
      let JB := fixedUSlice (bondiMap (r uIn) '' DB) uIn
      let fE := incomingBondiScalar D (rε uIn ε) (φε uIn ε) uIn
      let fB := incomingBondiScalar DB (r uIn) (φ uIn) uIn
      ∀ ρ ∈ (fun v => rε uIn ε (uIn,v)) '' {v | (uIn,v) ∈ firstStripUV c Λ uIn ε},
        ∀ i : ℕ, i ≤ 2 →
          |iteratedDerivWithin i fE JE ρ-iteratedDerivWithin i fB JB ρ| ≤ C*ε) :
    ∀ uIn ∈ Ico (-U) 0, ∃ C > 0, ∃ εIn > 0,
      ∀ ε ∈ Ioo 0 (min εIn (min E (ε₁ uIn))),
      let D := firstStripDomain c Λ uIn ε
      let DB := regionI c Λ uIn ∪ regionII c Λ uIn
      let JE := fixedUSlice (bondiMap (rε uIn ε) '' D) uIn
      let JB := fixedUSlice (bondiMap (r uIn) '' DB) uIn
      let fE := incomingBondiScalar D (rε uIn ε) (φε uIn ε) uIn
      let fB := incomingBondiScalar DB (r uIn) (φ uIn) uIn
      ∀ ρ ∈ (fun v => rε uIn ε (uIn,v)) '' {v | (uIn,v) ∈ firstStripUV c Λ uIn ε},
        |fE ρ-fB ρ| ≤ C*ε ∧
        |derivWithin fE JE ρ-derivWithin fB JB ρ| ≤ C*ε ∧
        |iteratedDerivWithin 2 fE JE ρ-iteratedDerivWithin 2 fB JB ρ| ≤ C*ε := by
  intro uIn huIn
  obtain ⟨C,hC,εIn,hεIn,h⟩ := hRIIE1CIN uIn huIn
  refine ⟨C,hC,εIn,hεIn,?_⟩
  intro ε hε D DB JE JB fE fB ρ hρ
  refine ⟨?_,?_,h ε hε ρ hρ 2 (by omega)⟩
  · simpa only [iteratedDerivWithin_zero] using h ε hε ρ hρ 0 (by omega)
  · simpa only [iteratedDerivWithin_one] using h ε hε ρ hρ 1 (by omega)

end CriticalCollapse.EpsChainB
