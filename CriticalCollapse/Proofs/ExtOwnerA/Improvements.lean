module

public import CriticalCollapse.Proofs.P5a288.Energies
public import CriticalCollapse.Proofs.P5a288.Absorption

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open P5a288
open Set

/-- Graph node P:main-proposition-auxiliary-exterior-region#improve-a4
(source L2093–2098; P51-P52-IMPROVE L33–40): the exact I4 conclusion
and SM52 consequence of the open predecessor give the source cubic bound and the improved
A4 bound under SM52. K is fixed before every point and endpoint. -/
theorem mainPropositionAuxiliaryExteriorRegion_improveA4_of_inputs
    (n k : ℕ) (K : ℝ) (hK : 0 ≤ K)
    {a b T U V₀ δ₁ : ℝ} {D : Set (ℝ × ℝ)} {ψ : ℝ × ℝ → ℝ}
    (hδ₁ : 0 ≤ δ₁) (hTV : T ≤ V₀)
    (hu : ∀ u ∈ Icc a b, 0 < |u| ∧ |u| ≤ U)
    (hP5impA4 : (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      exteriorEnergyV D ψ b i (u,V) ≤
        K*V^3*|u|^(2*((i:ℝ)+1)*(Elem.b0c n^2+1)+2*δ₁)) ∧
      (K*V₀*U^(2*δ₁) ≤ 1/2 → ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      exteriorEnergyV D ψ b i (u,V) ≤
        (1/2:ℝ)*V^2*|u|^(2*((i:ℝ)+1)*(Elem.b0c n^2+1)))) :
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      exteriorEnergyV D ψ b i (u,V) ≤
        K*V^3*|u|^(2*((i:ℝ)+1)*(Elem.b0c n^2+1)+2*δ₁)) ∧
    (K*V₀*U^(2*δ₁) ≤ 1/2 →
      ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        exteriorEnergyV D ψ b i (u,V) ≤
          (1/2:ℝ)*V^2*|u|^(2*((i:ℝ)+1)*(Elem.b0c n^2+1))) := by
  have p5impA4 := hP5impA4.1
  refine ⟨p5impA4,?_⟩
  intro hsmall u hu' V hV i hi
  exact energy_absorption hK (hu u hu').1 (hu u hu').2 hV.1
    (hV.2.trans hTV) (by linarith) hsmall (p5impA4 u hu' V hV i hi)

/-- Graph node P:main-proposition-auxiliary-exterior-region#improve-a3
(source L2108–2109; P51-P52-IMPROVE L101–110): I3 implies both the
paper's V^(5/2) bound and the half A3 bound. The full I3 predecessor includes its SM52 consequence. The stronger cubic I3 bound
is retained, with its original uniform coefficient. -/
theorem mainPropositionAuxiliaryExteriorRegion_improveA3_of_inputs
    (n k : ℕ) (K : ℝ) (hK : 0 ≤ K)
    {a b T U V₀ δ₁ : ℝ} {D : Set (ℝ × ℝ)} {ψ : ℝ × ℝ → ℝ}
    (hδ₁ : 0 ≤ δ₁) (hTV : T ≤ V₀) (hV₀ : V₀ ≤ 1)
    (hu : ∀ u ∈ Icc a b, 0 < |u| ∧ |u| ≤ U) (hU : U ≤ 1)
    (hP5impA3 : (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      exteriorFluxU D ψ b i (u,V) ≤
        K*V^3*|u|^(2*((i:ℝ)+1)*(Elem.b0c n^2+1)+δ₁)) ∧
      (K*V₀*U^δ₁ ≤ 1/2 → ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      exteriorFluxU D ψ b i (u,V) ≤
        (1/2:ℝ)*V^2*|u|^(2*((i:ℝ)+1)*(Elem.b0c n^2+1)))) :
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      exteriorFluxU D ψ b i (u,V) ≤
        K*V^(5/2:ℝ)*|u|^(2*((i:ℝ)+1)*(Elem.b0c n^2+1))) ∧
    (K*V₀*U^δ₁ ≤ 1/2 →
      ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        exteriorFluxU D ψ b i (u,V) ≤
          (1/2:ℝ)*V^2*|u|^(2*((i:ℝ)+1)*(Elem.b0c n^2+1))) := by
  have p5impA3 := hP5impA3.1
  constructor
  · intro u hu' V hV i hi
    have hx := hu u hu'
    have hx1 : |u| ≤ 1 := hx.2.trans hU
    have hv1 : V ≤ 1 := hV.2.trans (hTV.trans hV₀)
    have hvpow : V^3 ≤ V^(5/2:ℝ) := by
      by_cases hz : V = 0
      · subst V; norm_num
      · rw [← Real.rpow_natCast V 3]
        exact Real.rpow_le_rpow_of_exponent_ge
          (lt_of_le_of_ne hV.1 (Ne.symm hz)) hv1 (by norm_num)
    have hxpow : |u|^(2*((i:ℝ)+1)*(Elem.b0c n^2+1)+δ₁) ≤
        |u|^(2*((i:ℝ)+1)*(Elem.b0c n^2+1)) :=
      Real.rpow_le_rpow_of_exponent_ge hx.1 hx1 (by linarith)
    apply (p5impA3 u hu' V hV i hi).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left hvpow hK) hxpow
      (Real.rpow_nonneg hx.1.le _) (mul_nonneg hK (Real.rpow_nonneg hV.1 _))
  · intro hsmall u hu' V hV i hi
    exact energy_absorption hK (hu u hu').1 (hu u hu').2 hV.1
      (hV.2.trans hTV) hδ₁ hsmall (p5impA3 u hu' V hV i hi)

/-- Graph node P:main-proposition-auxiliary-exterior-region#improve-a2
(source L2116–2118; P51-P52-IMPROVE L112–129): I2 gives the displayed
sum with the outgoing epsilon term and the improved A2 inequality. Both I2 and its SM52 consequence are in the named predecessor. The
same coefficient C is independent of both bootstrap exponents. -/
theorem mainPropositionAuxiliaryExteriorRegion_improveA2_of_inputs
    (n k : ℕ) (C : ℝ) (hC : 0 ≤ C)
    {a b T U ε δ₂ : ℝ} {B D : Set (ℝ × ℝ)} {Ω Ωa : ℝ × ℝ → ℝ}
    (hε : 0 ≤ ε) (hδ₂ : δ₂ ≤ Elem.b0c n^2+1)
    (hu : ∀ u ∈ Icc a b, 0 < |u| ∧ |u| ≤ U)
    (hP5impA2 : (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i] (fun p => Real.log (Ωa p))) (u,V) -
        ((partialV B)^[i] (fun p => Real.log (Ω p))) (u,0)| ≤
          C*V*|u|^(((i:ℝ)+1)*(Elem.b0c n^2+1))) ∧
      (C*U^(Elem.b0c n^2+1-δ₂) ≤ 1/2 → ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i] (fun p => Real.log (Ωa p))) (u,V) -
        ((partialV B)^[i] (fun p => Real.log (Ω p))) (u,0)| ≤
          (1/2:ℝ)*V*|u|^((i:ℝ)*(Elem.b0c n^2+1)+δ₂))) :
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i] (fun p => Real.log (Ωa p))) (u,V) -
        ((partialV B)^[i] (fun p => Real.log (Ω p))) (u,0)| ≤
          C*(V*ε^(((i:ℝ)+1)*(Elem.b0c n^2+1)) +
            V*|u|^(((i:ℝ)+1)*(Elem.b0c n^2+1)))) ∧
    (C*U^(Elem.b0c n^2+1-δ₂) ≤ 1/2 →
      ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        |((partialV D)^[i] (fun p => Real.log (Ωa p))) (u,V) -
          ((partialV B)^[i] (fun p => Real.log (Ω p))) (u,0)| ≤
            (1/2:ℝ)*V*|u|^((i:ℝ)*(Elem.b0c n^2+1)+δ₂)) := by
  have p5impA2 := hP5impA2.1
  constructor
  · intro u hu' V hV i hi
    apply (p5impA2 u hu' V hV i hi).trans
    have hh : 0 ≤ C*V*ε^(((i:ℝ)+1)*(Elem.b0c n^2+1)) :=
      mul_nonneg (mul_nonneg hC hV.1) (Real.rpow_nonneg hε _)
    nlinarith
  · intro hsmall u hu' V hV i hi
    have hs : C*|u|^(Elem.b0c n^2+1-δ₂) ≤ 1/2 := by
      apply le_trans _ hsmall
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg u) (hu u hu').2 (sub_nonneg.mpr hδ₂)) hC
    exact p5impA2_absorption (hu u hu').1 hV.1 hs (p5impA2 u hu' V hV i hi)

end CriticalCollapse.ExtOwnerA
