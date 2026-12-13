module

public import CriticalCollapse.Proofs.ExtOwnerD.H13

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set P51x289

/-- Graph node P51E3: assemble
all thirteen rows and the continuous top u-slice derivatives, deriving H13
inside the proof. The four remaining row inputs are the complete predecessor
conclusions. All constants and cutoffs precede the domain and fields. -/
theorem p51e3_of_inputs (n k : ℕ) (Λ κ C_H U Vstar C_P C_B K₉ K₁₁ : ℝ)
    (K₄ : ℕ → ℝ) (hC_H : 1 ≤ C_H) (hU : 0 < U)
    (hVstar : 0 < Vstar) (hC_P : 0 < C_P) (hC_B : 1 ≤ C_B) :
    ∃ U_E V_E C : ℝ, 0 < U_E ∧ 0 < V_E ∧ 1 ≤ C ∧
      U_E = min U (min (1/2) ((4*C_B)^(-(1/(Elem.b0c n^2+1))))) ∧
      V_E = min Vstar (Real.log 2/(2*C_H*C_P)) ∧
    ∀ uIn V₀ : ℝ, |uIn| ≤ U_E → uIn < 0 → 0 < V₀ → V₀ ≤ V_E →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let D := exterior uIn V₀
    let I := Ico uIn 0
    let w := Elem.b0c n^2+1
    IsDoubleNullSolution k Λ D Ω2 r φ →
    (hP51E3Base : ∀ p ∈ D,
      (C_B⁻¹*|Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C_B*|Real.log (-p.1)|) ∧
      (C_B⁻¹*|p.1|⁻¹ ≤ |partialU D φ p| ∧ |partialU D φ p| ≤ C_B*|p.1|⁻¹) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] φ) p| ≤ C_B*|p.1|^((j:ℝ)*w)) ∧
      |r p+p.1/2| ≤ C_B*|p.1|^(w+1) ∧
      |partialU D r p+1/2| ≤ C_B*|p.1|^w ∧
      |partialV D r p-(κ/2)*|p.1|^(w+1)| ≤ C_B*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      (∀ i : ℕ, i ≤ k+1 → |((partialV D)^[i] r) p| ≤ C_B*|p.1|^((i:ℝ)*w+1)) ∧
      (C_B⁻¹*|p.1|^(w-1) ≤ Ω2 p ∧ Ω2 p ≤ C_B*|p.1|^(w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun q => Real.log (Ω2 q))) p| ≤ C_B*|p.1|^((j:ℝ)*w))) →
    (hP51E3H4 : ∀ p ∈ D, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      HasDerivWithinAt (fun u => ((partialV D)^[j] φ) (u,p.2))
        (((partialV D)^[j-1] (Ode4.bn08PhiSource D r φ)) p) I p.1 ∧
      |Cm232.mixedV I D j φ p| ≤ K₄ j*|p.1|^((j:ℝ)*w-1)) →
    (hP51E3H9 : ∀ p ∈ D, ∀ i : ℕ, i ≤ k+1 →
      (1 ≤ i → HasDerivWithinAt (fun u => ((partialV D)^[i] r) (u,p.2))
        (((partialV D)^[i-1] (Ode4.bn08RadiusSource Λ Ω2 r)) p) I p.1) ∧
      |Cm232.mixedV I D i r p| ≤ K₉*|p.1|^((i:ℝ)*w)) →
    (hP51E3H11 : ∀ p ∈ D,
      |partialU D Ω2 p| ≤ K₁₁*|p.1|^(w-2)) →
    (∀ p ∈ D,
      (C⁻¹*|Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C*|Real.log (-p.1)|) ∧
      (C⁻¹*|p.1|⁻¹ ≤ |partialU D φ p| ∧ |partialU D φ p| ≤ C*|p.1|⁻¹) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] φ) p| ≤ C*|p.1|^((j:ℝ)*w)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |Cm232.mixedV I D j φ p| ≤ C*|p.1|^((j:ℝ)*w-1)) ∧
      |r p+p.1/2| ≤ C*|p.1|^(w+1) ∧
      |partialU D r p+1/2| ≤ C*|p.1|^w ∧
      |partialV D r p-(κ/2)*|p.1|^(w+1)| ≤ C*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      (∀ i : ℕ, i ≤ k+1 → |((partialV D)^[i] r) p| ≤ C*|p.1|^((i:ℝ)*w+1)) ∧
      (∀ i : ℕ, i ≤ k+1 → |Cm232.mixedV I D i r p| ≤ C*|p.1|^((i:ℝ)*w)) ∧
      (C⁻¹*|p.1|^(w-1) ≤ Ω2 p ∧ Ω2 p ≤ C*|p.1|^(w-1)) ∧
      |partialU D Ω2 p| ≤ C*|p.1|^(w-2) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun q => Real.log (Ω2 q))) p| ≤ C*|p.1|^((j:ℝ)*w)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |Cm232.mixedV I D j (fun q => Real.log (Ω2 q)) p| ≤ C*|p.1|^((j:ℝ)*w-1))) ∧
    (∀ p ∈ D,
      HasDerivWithinAt (fun u => ((partialV D)^[k] φ) (u,p.2))
        (((partialV D)^[k-1] (Ode4.bn08PhiSource D r φ)) p) I p.1 ∧
      HasDerivWithinAt (fun u => ((partialV D)^[k] (fun q => Real.log (Ω2 q))) (u,p.2))
        (((partialV D)^[k-1] (Ode4.bn08LogSource Λ D Ω2 φ)) p) I p.1 ∧
      HasDerivWithinAt (fun u => ((partialV D)^[k+1] r) (u,p.2))
        (((partialV D)^[k] (Ode4.bn08RadiusSource Λ Ω2 r)) p) I p.1) ∧
    ContinuousOn ((partialV D)^[k-1] (Ode4.bn08PhiSource D r φ)) D ∧
    ContinuousOn ((partialV D)^[k-1] (Ode4.bn08LogSource Λ D Ω2 φ)) D ∧
    ContinuousOn ((partialV D)^[k] (Ode4.bn08RadiusSource Λ Ω2 r)) D := by
  obtain ⟨K₁₃,hK₁₃,h13⟩ := p51e3H13_of_inputs k Λ C_B K₄ hC_B
  obtain ⟨U_E,V_E,C,hUE,hVE,hC,hUeq,hVeq,hrows⟩ :=
    P51x289.p51e3_of_inputs n k Λ κ C_H U Vstar C_P C_B K₉ K₁₁ K₁₃ K₄
      hC_H hU hVstar hC_P hC_B
  refine ⟨U_E,V_E,C,hUE,hVE,hC,hUeq,hVeq,?_⟩
  intro uIn V₀ huIn hu hV₀ hV Ω2 r φ
  dsimp only
  intro hs hBase h4 h9 h11
  have hcut : |uIn| ≤ min (1/2) ((4*C_B)^(-(1/(Elem.b0c n^2+1)))) := by
    rw [hUeq] at huIn
    exact huIn.trans (min_le_right _ _)
  exact hrows uIn V₀ huIn hu hV₀ hV Ω2 r φ hs hBase
    (fun p hp j hj hjk => (h4 p hp j hj hjk).2)
    (fun p hp i hi => (h9 p hp i hi).2) h11
    (h13 n κ uIn V₀ hu hV₀ hcut Ω2 r φ hs hBase h4)

end CriticalCollapse.ExtOwnerD
