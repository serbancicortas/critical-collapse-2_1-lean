module

public import CriticalCollapse.Proofs.Cm232.Wave
public import CriticalCollapse.Proofs.Elem.B0Par

@[expose] public section
namespace CriticalCollapse.P51x289
open Set MeasureTheory

/-- The incoming difference energy G_i of main-2026-12-04.tex L2200,
P51-P52-IMPROVE L248–249; mixed derivatives are the classical u-slice derivatives. -/
noncomputable def incomingDifferenceEnergy (D : Set (ℝ × ℝ))
    (Φ : ℝ × ℝ → ℝ) (uIn ε : ℝ) (i : ℕ) (u V : ℝ) : ℝ :=
  ∫ s in u..(-ε), |s| *(Cm232.mixedV (Icc uIn (-ε)) D i Φ (s,V))^2

/-- The outgoing flux plus bulk difference energy H_i of
main-2026-12-04.tex L2201, P51-P52-IMPROVE L248–249. -/
noncomputable def outgoingDifferenceEnergy (D : Set (ℝ × ℝ))
    (Φ : ℝ × ℝ → ℝ) (ε : ℝ) (i : ℕ) (u V : ℝ) : ℝ :=
  (∫ t in 0..V, (((partialV D)^[i+1] Φ) (u,t))^2) +
    (∫ s in u..(-ε), ∫ t in 0..V, |s|⁻¹*(((partialV D)^[i+1] Φ) (s,t))^2)

/-- Graph node P:main-proposition-exterior-region#difference-bootstrap
(L2256): the five exponents can be fixed with the paper's strict order. -/
theorem difference_exponents (n : ℕ) :
    let w := Elem.b0c n^2+1
    ∃ χ η₁ η₂ η₃ η₄ : ℝ,
      0 < χ ∧ 0 < η₃ ∧ η₃ < η₁ ∧ η₁ < η₂ ∧ η₂ < η₄ ∧ η₄ < w-χ := by
  dsimp only
  let w := Elem.b0c n^2+1
  have hw : 0 < w := by dsimp [w]; positivity
  refine ⟨w/6,w/3,w/2,w/6,2*w/3,?_⟩
  change 0 < w/6 ∧ 0 < w/6 ∧ w/6 < w/3 ∧ w/3 < w/2 ∧ w/2 < 2*w/3 ∧ 2*w/3 < w-w/6
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

/-- Graph node P:main-proposition-exterior-region#difference-bootstrap
(L2256; P51-P52-IMPROVE L243–272): its seven open graph predecessors are
explicit, separate hypotheses. DCONT supplies the global half-constant bounds;
the preliminary predecessor is then applied on the full rectangle. The
conclusion is the literal eight clauses A1–A4, preliminary 1–3 and F. -/
theorem mainPropositionExteriorRegion_differenceBootstrap_of_inputs
    {k : ℕ} {uIn ε V₀ χ w η₁ η₂ η₃ η₄ C_PRE C₁ C₂ C₃ C₄ : ℝ}
    {Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ}
    (hε : 0 < ε) (hεin : ε < -uIn) (hV₀ : 0 ≤ V₀) :
    let D := Icc uIn (-ε) ×ˢ Icc 0 V₀
    let Φ := fun p => φδ p-φε p
    let R := fun p => rδ p-rε p
    let L := fun p => Ωδ p-Ωε p
    let Λℓ := fun p => Real.log (Ωδ p)-Real.log (Ωε p)
    let F := Cm232.differenceForcing D rδ rε φε
    (_hDifferenceBootstrapSetup : ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 V₀,
      V = 0 ∨ u = -ε → ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] Λℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
      incomingDifferenceEnergy D Φ uIn ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
      outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) →
    (_hDifferenceImproveA1 : ∀ a ∈ Icc uIn (-ε), ∀ t ∈ Icc 0 V₀,
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] Λℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
      incomingDifferenceEnergy D Φ uIn ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
      outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) →
      ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t,
      (|((partialV D)^[1] R) (u,V)| ≤ C₁*ε^χ*V^(3/2:ℝ)*|u|^(w+1)*(|u|^η₄+|u|^w)) ∧
      (∀ i : ℕ, 1 ≤ i → i+1 ≤ k → |((partialV D)^[i+1] R) (u,V)| ≤
        C₁*ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₂))) →
    (_hDifferenceImproveA2 : ∀ a ∈ Icc uIn (-ε), ∀ t ∈ Icc 0 V₀,
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] Λℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
      incomingDifferenceEnergy D Φ uIn ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
      outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) →
    ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i] Λℓ) (u,V)| ≤ C₂*(V*ε^(((i:ℝ)+1)*w)+ε^χ*V^2*|u|^(((i:ℝ)+1)*w)+ε^χ*V^(3/2:ℝ)*|u|^((i:ℝ)*w+η₄))) →
    (_hDifferenceImproveA3 : ∀ a ∈ Icc uIn (-ε), ∀ t ∈ Icc 0 V₀,
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] Λℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
      incomingDifferenceEnergy D Φ uIn ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
      outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) →
    ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
      incomingDifferenceEnergy D Φ uIn ε i u V ≤ C₃*ε^(2*χ)*V^(5/2:ℝ)*|u|^(2*(i:ℝ)*w+η₃)*(|u|^η₄+|u|^w)) →
    (_hDifferenceImproveA4 : ∀ a ∈ Icc uIn (-ε), ∀ t ∈ Icc 0 V₀,
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] Λℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
      incomingDifferenceEnergy D Φ uIn ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
      outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) →
    ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
      outgoingDifferenceEnergy D Φ ε i u V ≤ C₄*ε^(2*χ)*V^2*|u|^(2*((i:ℝ)+1)*w-2*χ)) →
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
  intro hSetup hA1 hA2 hA3 hA4 hPre hCont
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

end CriticalCollapse.P51x289
