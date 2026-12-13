module

public import CriticalCollapse.Proofs.P51x289.Bootstrap
public import CriticalCollapse.Proofs.P51x289.LowExport
public import CriticalCollapse.Proofs.ExtOwnerC.Continuity

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set P51x289

/-- Graph node P:main-proposition-exterior-region#difference-bootstrap
(main-2026-12-04.tex L2256): the full DCONT conclusion and the full
preliminary conclusion supply all eight source bounds on the rectangle.
The five redundant setup/improvement binders of the prior composition
are removed; their role belongs in the proof of DCONT. -/
theorem mainPropositionExteriorRegion_differenceBootstrap_of_inputs
    (n k : ℕ) {uIn ε V₀ χ η₁ η₂ η₃ η₄ C_PRE : ℝ}
    {Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ}
    (hε : 0 < ε) (hεin : ε < -uIn) (hV₀ : 0 ≤ V₀) :
    let w := Elem.b0c n^2+1
    let D := Icc uIn (-ε) ×ˢ Icc 0 V₀
    let Φ := fun p => φδ p-φε p
    let R := fun p => rδ p-rε p
    let L := fun p => Ωδ p-Ωε p
    let Λℓ := fun p => Real.log (Ωδ p)-Real.log (Ωε p)
    let F := Cm232.differenceForcing D rδ rε φε
    (hDifferencePreliminaryEstimates : ∀ a ∈ Icc uIn (-ε), ∀ t ∈ Icc 0 V₀,
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] Λℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂)) →
      ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i] R) (u,V)| ≤ C_PRE*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] L) (u,V)| ≤ C_PRE*ε^χ*V*|u|^((i:ℝ)*w+(w-1)+η₂) ∧
      |Cm232.mixedV (Icc uIn (-ε)) D i R (u,V)| ≤ C_PRE*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+η₂) ∧
      |((partialV D)^[i] F) (u,V)| ≤ C_PRE*ε^χ*V*|u|^(((i:ℝ)+1)*w+η₁-1)) →
    (hP5IMPDCONT : ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 V₀, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i+1] R) (u,V)| ≤ (1/2)*ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] Λℓ) (u,V)| ≤ (1/2)*ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
      incomingDifferenceEnergy D Φ uIn ε i u V ≤ (1/2)*ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
      outgoingDifferenceEnergy D Φ ε i u V ≤ (1/2)*ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) →
    ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 V₀, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] Λℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
      incomingDifferenceEnergy D Φ uIn ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
      outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄) ∧
      |((partialV D)^[i] R) (u,V)| ≤ C_PRE*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] L) (u,V)| ≤ C_PRE*ε^χ*V*|u|^((i:ℝ)*w+(w-1)+η₂) ∧
      |Cm232.mixedV (Icc uIn (-ε)) D i R (u,V)| ≤ C_PRE*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+η₂) ∧
      |((partialV D)^[i] F) (u,V)| ≤ C_PRE*ε^χ*V*|u|^(((i:ℝ)+1)*w+η₁-1) := by
  dsimp only
  intro hPre hCont
  let w := Elem.b0c n^2+1
  have hclosed : ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 V₀, ∀ i : ℕ, i+1 ≤ k →
      |((partialV (Icc uIn (-ε) ×ˢ Icc 0 V₀))^[i+1] (fun p => rδ p-rε p)) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV (Icc uIn (-ε) ×ˢ Icc 0 V₀))^[i] (fun p => Real.log (Ωδ p)-Real.log (Ωε p))) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
      incomingDifferenceEnergy (Icc uIn (-ε) ×ˢ Icc 0 V₀) (fun p => φδ p-φε p) uIn ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
      outgoingDifferenceEnergy (Icc uIn (-ε) ×ˢ Icc 0 V₀) (fun p => φδ p-φε p) ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄) := by
    intro u hu V hV i hi
    obtain ⟨h1,h2,h3,h4⟩ := hCont u hu V hV i hi
    have hVp : 0 ≤ V := hV.1
    have hW1 : 0 ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) := by positivity
    have hW2 : 0 ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) := by positivity
    have hW3 : 0 ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) := by positivity
    have hW4 : 0 ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄) := by positivity
    refine ⟨h1.trans ?_,h2.trans ?_,h3.trans ?_,h4.trans ?_⟩ <;> nlinarith
  intro u hu V hV i hi
  have hpre := hPre uIn ⟨le_rfl,by linarith⟩ V₀ ⟨hV₀,le_rfl⟩
    (fun s hs t ht j hj => ⟨(hclosed s hs t ht j hj).1,(hclosed s hs t ht j hj).2.1⟩)
    u hu V hV i hi
  obtain ⟨h1,h2,h3,h4⟩ := hclosed u hu V hV i hi
  exact ⟨h1,h2,h3,h4,hpre⟩


end CriticalCollapse.ExtOwnerC
