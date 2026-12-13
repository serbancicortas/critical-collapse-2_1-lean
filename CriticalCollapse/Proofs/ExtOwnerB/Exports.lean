module

public import CriticalCollapse.Proofs.ExtOwnerB.TopLapse
public import CriticalCollapse.Proofs.ExtOwnerB.TopRadius
public import CriticalCollapse.Proofs.P51x289.Bootstrap

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph node P:main-proposition-auxiliary-exterior-region#pointwise-dvk-lapse
(source L2153–2156): TL implies the full printed chain through the epsilon
term as well as the final bound. Its complete predecessor conclusion is
an explicit hypothesis, with coefficient fixed before epsilon and fields. -/
theorem mainPropositionAuxiliaryExteriorRegion_pointwiseDvkLapse_of_inputs
    (n k : ℕ) (C : ℝ) (hC : 0 ≤ C)
    {a ε T : ℝ} {Ω : ℝ × ℝ → ℝ} (hε : 0 < ε) :
    let D := Icc a (-ε) ×ˢ Icc 0 T
    let q := (k:ℝ)*(Elem.b0c n^2+1)
    (hP52GTL : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T,
      |((partialV D)^[k] (fun p => Real.log (Ω p))) (u,V)| ≤ C*|u|^q) →
    ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T,
      |((partialV D)^[k] (fun p => Real.log (Ω p))) (u,V)| ≤ C*(ε^q+|u|^q) ∧
      C*(ε^q+|u|^q) ≤ (2*C)*|u|^q ∧
      |((partialV D)^[k] (fun p => Real.log (Ω p))) (u,V)| ≤ (2*C)*|u|^q := by
  dsimp only
  intro hTL u hu V hV
  have hu0 : u < 0 := hu.2.trans_lt (neg_neg_of_pos hε)
  have hεu : ε ≤ |u| := by rw [abs_of_neg hu0]; linarith [hu.2]
  have hq : 0 ≤ (k:ℝ)*(Elem.b0c n^2+1) := by positivity
  have hp := Real.rpow_le_rpow hε.le hεu hq
  have hεp := Real.rpow_nonneg hε.le ((k:ℝ)*(Elem.b0c n^2+1))
  have hup := Real.rpow_nonneg (abs_nonneg u) ((k:ℝ)*(Elem.b0c n^2+1))
  have hb := hTL u hu V hV
  constructor
  · nlinarith
  · constructor <;> nlinarith

/-- Graph node P:main-proposition-auxiliary-exterior-region#pointwise-dvk-r
(source L2159–2161): the complete TR export is the pointwise radius
conclusion; there is no further analytic input or change of domain. -/
theorem mainPropositionAuxiliaryExteriorRegion_pointwiseDvkR_of_inputs
    (n k : ℕ) (C : ℝ) {a ε T : ℝ} {r : ℝ × ℝ → ℝ}
    (hP52GTR : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T,
      |((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[k+1] r) (u,V)| ≤
        C*|u|^(((k:ℝ)+1)*(Elem.b0c n^2+1)+1)) :
    ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T,
      |((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[k+1] r) (u,V)| ≤
        C*|u|^(((k:ℝ)+1)*(Elem.b0c n^2+1)+1) := hP52GTR

/-- Graph node P:main-proposition-exterior-region#difference-preliminary-estimates
(source L2206–2215, P52-GAPS L190–204): the full D-PRE predecessor gives
all four source clauses together, including the actual difference forcing.
The same coefficient, fixed before the rectangle and fields, is retained. -/
theorem mainPropositionExteriorRegion_differencePreliminaryEstimates_of_inputs
    (n k : ℕ) (C : ℝ) {a ε T χ η₁ η₂ : ℝ}
    {Ωδ rδ Ωε rε φε : ℝ × ℝ → ℝ} :
    let D := Icc a (-ε) ×ˢ Icc 0 T
    let w := Elem.b0c n^2+1
    let R := fun p => rδ p-rε p
    let L := fun p => Ωδ p-Ωε p
    let F := Cm232.differenceForcing D rδ rε φε
    (hP53GDPRE : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i] R) (u,V)| ≤ C*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] L) (u,V)| ≤ C*ε^χ*V*|u|^((i:ℝ)*w+(w-1)+η₂) ∧
      |Cm232.mixedV (Icc a (-ε)) D i R (u,V)| ≤ C*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+η₂) ∧
      |((partialV D)^[i] F) (u,V)| ≤ C*ε^χ*V*|u|^(((i:ℝ)+1)*w+η₁-1)) →
    ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i] R) (u,V)| ≤ C*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] L) (u,V)| ≤ C*ε^χ*V*|u|^((i:ℝ)*w+Elem.b0c n^2+η₂) ∧
      |Cm232.mixedV (Icc a (-ε)) D i R (u,V)| ≤ C*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+η₂) ∧
      |((partialV D)^[i] F) (u,V)| ≤ C*ε^χ*V*|u|^(((i:ℝ)+1)*w+η₁-1) := by
  dsimp only
  intro hPre u hu V hV i hi
  simpa only [add_sub_cancel_right] using hPre u hu V hV i hi

/-- Graph node P:main-proposition-exterior-region#difference-improve-a3
(source L2230–2237; P51-P52-IMPROVE L196–205): retain both clauses of
the complete DA3 predecessor, including its SM51 implication. The raw
V^(5/2) estimate and the half-bootstrap conclusion are stated directly. -/
theorem mainPropositionExteriorRegion_differenceImproveA3_of_inputs
    (n k : ℕ) (K C_d : ℝ) {a ε T U χ η₁ η₂ η₃ η₄ : ℝ}
    {D : Set (ℝ × ℝ)} {Φ : ℝ × ℝ → ℝ} :
    let w := Elem.b0c n^2+1
    (hP5IMPDA3 :
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        P51x289.incomingDifferenceEnergy D Φ a ε i u V ≤
          K*ε^(2*χ)*V^(5/2:ℝ)*|u|^(2*(i:ℝ)*w+η₃)*(|u|^η₄+|u|^w)) ∧
      (C_d*(U^(2*(w-χ-η₄))+U^(η₄-η₃)+U^(w-χ-η₂)+U^(η₄-η₂)+U^(η₂-η₁)+U^w) ≤ 1/2 →
        ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        P51x289.incomingDifferenceEnergy D Φ a ε i u V ≤
          (1/2:ℝ)*ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃))) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      P51x289.incomingDifferenceEnergy D Φ a ε i u V ≤
        K*ε^(2*χ)*V^(5/2:ℝ)*|u|^(2*(i:ℝ)*w+η₃)*(|u|^η₄+|u|^w)) ∧
    (C_d*(U^(2*(w-χ-η₄))+U^(η₄-η₃)+U^(w-χ-η₂)+U^(η₄-η₂)+U^(η₂-η₁)+U^w) ≤ 1/2 →
      ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      P51x289.incomingDifferenceEnergy D Φ a ε i u V ≤
        (1/2:ℝ)*ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃)) := by
  dsimp only
  intro hDA3
  exact ⟨hDA3.1,hDA3.2⟩

end CriticalCollapse.ExtOwnerB
