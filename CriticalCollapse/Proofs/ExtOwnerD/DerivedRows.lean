module

public import CriticalCollapse.Proofs.ExtOwnerD.Assembly
public import CriticalCollapse.Proofs.ExtOwnerC.H4
public import CriticalCollapse.Proofs.ExtOwnerC.H11

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set P51x289

/-- P51E3: the complete E3 conclusion from BASE and the full convergence result.
H4 and H9 follow from BASE. H11 follows from BASE and tangential matching.
H13 is proved in this development.
Every output constant precedes the cone, background and limit fields. -/
theorem p51e3_of_base_and_limit (n k : ℕ) (Λ κ C_H U Vstar C_P C_B : ℝ)
    (hC_H : 1 ≤ C_H) (hU : 0 < U) (hVstar : 0 < Vstar)
    (hC_P : 0 < C_P) (hC_B : 1 ≤ C_B) :
    ∃ U_E V_E C : ℝ, 0 < U_E ∧ 0 < V_E ∧ 1 ≤ C ∧
      U_E = min U (min (1/2) ((4*C_B)^(-(1/(Elem.b0c n^2+1))))) ∧
      V_E = min Vstar (Real.log 2/(2*C_H*C_P)) ∧
    ∀ uIn V₀ : ℝ, |uIn| ≤ U_E → uIn < 0 → 0 < V₀ → V₀ ≤ V_E →
    ∀ B : ExteriorBackground k n Λ κ C_H uIn,
    ∀ F : ExteriorAuxiliaryFamily B V₀,
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let D := exterior uIn V₀
    let I := Ico uIn 0
    let w := Elem.b0c n^2+1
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
    (hConvergenceAndLimitSolution : (IsDoubleNullSolution k Λ (exterior uIn V₀) Ω2 r φ ∧
      localCkLimit k uIn V₀ F.lapse Ω2 ∧ localCkLimit (k+1) uIn V₀ F.radius r ∧
      localCkLimit k uIn V₀ F.scalar φ ∧
      localCkLimit k uIn V₀ (fun ε p => Real.log (F.lapse ε p)) (fun p => Real.log (Ω2 p)) ∧ (∀ ε₀ : ℝ, 0 < ε₀ → ε₀ < -uIn → ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let K := exteriorAux uIn ε₀ V₀
      ∀ j : ℕ, ∀ p ∈ K,
        (j ≤ k → ‖iteratedFDerivWithin ℝ j (F.lapse ε) K p-iteratedFDerivWithin ℝ j Ω2 K p‖ ≤ C₀*ε^((Elem.b0c n^2+1)/6)) ∧
        (j ≤ k+1 → ‖iteratedFDerivWithin ℝ j (F.radius ε) K p-iteratedFDerivWithin ℝ j r K p‖ ≤ C₀*ε^((Elem.b0c n^2+1)/6)) ∧
        (j ≤ k → ‖iteratedFDerivWithin ℝ j (F.scalar ε) K p-iteratedFDerivWithin ℝ j φ K p‖ ≤ C₀*ε^((Elem.b0c n^2+1)/6))) ∧ (∀ u ∈ Ico uIn 0, Ω2 (u,0) = B.lapse (u,0) ∧ r (u,0) = B.radius (u,0) ∧ φ (u,0) = B.scalar (u,0)))) →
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
  obtain ⟨K₄,hK₄,h4⟩ := ExtOwnerC.p51e3H4_of_inputs n k Λ κ C_B hC_B
  obtain ⟨K₉,hK₉,h9⟩ := ExtOwnerC.p51e3H9_of_inputs n k Λ κ C_B hC_B
  let K₁₁ := C_B*(C_H^2+Vstar*(C_B^2+|Λ| * C_B/2))
  obtain ⟨U_E,V_E,C,hUE,hVE,hC,hUeq,hVeq,hrows⟩ :=
    p51e3_of_inputs n k Λ κ C_H U Vstar C_P C_B K₉ K₁₁ K₄
      hC_H hU hVstar hC_P hC_B
  refine ⟨U_E,V_E,C,hUE,hVE,hC,hUeq,hVeq,?_⟩
  intro uIn V₀ huIn hu hV₀ hV B F Ω2 r φ
  dsimp only
  intro hBase hConv
  have hs := hConv.1
  have hcut : |uIn| ≤ min (1/2) ((4*C_B)^(-(1/(Elem.b0c n^2+1)))) := by
    rw [hUeq] at huIn
    exact huIn.trans (min_le_right _ _)
  have hu1 : |uIn| ≤ 1 := (hcut.trans (min_le_left _ _)).trans (by norm_num)
  have hVstar' : V₀ ≤ Vstar := by
    rw [hVeq] at hV
    exact hV.trans (min_le_left _ _)
  exact hrows uIn V₀ huIn hu hV₀ hV Ω2 r φ hs hBase
    (h4 uIn V₀ hu hV₀ hcut Ω2 r φ hs hBase)
    (h9 uIn V₀ hu hV₀ hcut Ω2 r φ hs hBase)
    (ExtOwnerC.p51e3H11_of_inputs n k Λ κ C_H C_B Vstar
      ((Elem.b0c n^2+1)/6) hC_H hC_B hu hu1 hV₀ hVstar' B F Ω2 r φ hBase hConv)

/-- P51E3-H13: the full
BASE conclusion alone supplies the logarithmic-lapse mixed row, because
H4 is now proved internally through the read-only ExtOwnerC export.
The uniform coefficient still precedes the domain and fields. -/
theorem p51e3H13_of_base (n k : ℕ) (Λ κ C_B : ℝ)
    (hCB : 1 ≤ C_B) :
    ∃ K₁₃ : ℝ, 0 < K₁₃ ∧
    ∀ uIn V₀ : ℝ, uIn < 0 → 0 < V₀ →
    |uIn| ≤ min (1/2) ((4*C_B)^(-(1/(Elem.b0c n^2+1)))) →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution k Λ (exterior uIn V₀) Ω2 r φ →
    let D := exterior uIn V₀
    let I := Ico uIn 0
    let w := Elem.b0c n^2+1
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
    ∀ p ∈ D, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |Cm232.mixedV I D j (fun q => Real.log (Ω2 q)) p| ≤
        K₁₃*|p.1|^((j:ℝ)*w-1) := by
  obtain ⟨K₄,hK₄,h4⟩ := ExtOwnerC.p51e3H4_of_inputs n k Λ κ C_B hCB
  obtain ⟨K₁₃,hK₁₃,h13⟩ := p51e3H13_of_inputs k Λ C_B K₄ hCB
  refine ⟨K₁₃,hK₁₃,?_⟩
  intro uIn V₀ hu hV hcut Ω2 r φ hs
  dsimp only
  intro hBase
  exact h13 n κ uIn V₀ hu hV hcut Ω2 r φ hs hBase
    (h4 uIn V₀ hu hV hcut Ω2 r φ hs hBase)

end CriticalCollapse.ExtOwnerD
