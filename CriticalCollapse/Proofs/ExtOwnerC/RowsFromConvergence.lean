module

public import CriticalCollapse.Proofs.ExtOwnerC.RowsFromBootstrap
public import CriticalCollapse.Proofs.ExtOwnerC.FamilyBootstrap

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set P51x289 P5a288

/-- Graph nodes P51E3-BASE/RPOS/FDB/H9/H4/H11 (P51-E3-ROWS L120–253):
all six complete row conclusions from the complete convergence export.
The actual family's full bootstrap closure and all auxiliary predecessors
are proved internally from ExtOwnerA.Complete. Source exponents and both
positive thresholds are fixed before the domain, family and selected limit.
The displayed H11 constant uses the same chosen V_E. -/
theorem p51e3Rows_of_convergence
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ C_P C_B K₉ : ℝ, ∃ K₄ : ℕ → ℝ, ∃ U V_E : ℝ,
      1 ≤ C_P ∧ 1 ≤ C_B ∧ 0 < K₉ ∧ (∀ j, 0 < K₄ j) ∧ 0 < U ∧ U ≤ 1/2 ∧ 0 < V_E ∧ V_E ≤ 1 ∧
    ∀ χ a T : ℝ, a < 0 → |a| ≤ U → 0 < T → T ≤ V_E →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    ∀ ΩE rE φE : ℝ × ℝ → ℝ,
    let w := Elem.b0c n^2+1
    (hConvergenceAndLimitSolution :
      IsDoubleNullSolution k Λ (exterior a T) ΩE rE φE ∧
      localCkLimit k a T F.lapse ΩE ∧ localCkLimit (k+1) a T F.radius rE ∧
      localCkLimit k a T F.scalar φE ∧
      localCkLimit k a T (fun ε p => Real.log (F.lapse ε p)) (fun p => Real.log (ΩE p)) ∧
      (∀ ε₀ : ℝ, 0 < ε₀ → ε₀ < -a → ∃ C₀ : ℝ, 0 < C₀ ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        let K := exteriorAux a ε₀ T
        ∀ j : ℕ, ∀ p ∈ K,
          (j ≤ k → ‖iteratedFDerivWithin ℝ j (F.lapse ε) K p-iteratedFDerivWithin ℝ j ΩE K p‖ ≤ C₀*ε^χ) ∧
          (j ≤ k+1 → ‖iteratedFDerivWithin ℝ j (F.radius ε) K p-iteratedFDerivWithin ℝ j rE K p‖ ≤ C₀*ε^χ) ∧
          (j ≤ k → ‖iteratedFDerivWithin ℝ j (F.scalar ε) K p-iteratedFDerivWithin ℝ j φE K p‖ ≤ C₀*ε^χ)) ∧
      (∀ u ∈ Ico a 0, ΩE (u,0) = B.lapse (u,0) ∧ rE (u,0) = B.radius (u,0) ∧ φE (u,0) = B.scalar (u,0))) →
    let D := exterior a T
    (∀ p ∈ D,
      (C_B⁻¹*|Real.log (-p.1)| ≤ |φE p| ∧ |φE p| ≤ C_B*|Real.log (-p.1)|) ∧
      (C_B⁻¹*|p.1|⁻¹ ≤ |partialU D φE p| ∧ |partialU D φE p| ≤ C_B*|p.1|⁻¹) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] φE) p| ≤ C_B*|p.1|^((j:ℝ)*w)) ∧
      |rE p+p.1/2| ≤ C_B*|p.1|^(w+1) ∧
      |partialU D rE p+1/2| ≤ C_B*|p.1|^w ∧
      |partialV D rE p-(κ/2)*|p.1|^(w+1)| ≤ C_B*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      (∀ i : ℕ, i ≤ k+1 → |((partialV D)^[i] rE) p| ≤ C_B*|p.1|^((i:ℝ)*w+1)) ∧
      (C_B⁻¹*|p.1|^(w-1) ≤ ΩE p ∧ ΩE p ≤ C_B*|p.1|^(w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun q => Real.log (ΩE q))) p| ≤ C_B*|p.1|^((j:ℝ)*w))) ∧
    (∀ p ∈ D, |p.1|/4 ≤ rE p ∧ |partialU D rE p| ≤ 3/4 ∧ |rE p| ≤ |p.1|) ∧
    (∀ m ≤ k, ∀ p ∈ D,
      |((partialV D)^[m] (fun q => (rE q)⁻¹)) p| ≤ fdbReciprocalCoefficient C_B m*|p.1|^((m:ℝ)*w-1) ∧
      |((partialV D)^[m] ΩE) p| ≤ fdbLapseCoefficient C_B m*|p.1|^(w-1+(m:ℝ)*w)) ∧
    (∀ p ∈ D, ∀ i ≤ k+1,
      (1 ≤ i → HasDerivWithinAt (fun u => ((partialV D)^[i] rE) (u,p.2))
        (((partialV D)^[i-1] (Ode4.bn08RadiusSource Λ ΩE rE)) p) (Ico a 0) p.1) ∧
      |Cm232.mixedV (Ico a 0) D i rE p| ≤ K₉*|p.1|^((i:ℝ)*w)) ∧
    (∀ p ∈ D, ∀ j, 1 ≤ j → j ≤ k →
      HasDerivWithinAt (fun u => ((partialV D)^[j] φE) (u,p.2))
        (((partialV D)^[j-1] (Ode4.bn08PhiSource D rE φE)) p) (Ico a 0) p.1 ∧
      |Cm232.mixedV (Ico a 0) D j φE p| ≤ K₄ j*|p.1|^((j:ℝ)*w-1)) ∧
    (∀ p ∈ D, |partialU D ΩE p| ≤
      C_B*(C_H^2+V_E*(C_B^2+|Λ| *C_B/2))*|p.1|^(w-2)) := by
  obtain ⟨C_P,C_B,K₉,K₄,U,hCP,hCB,hK₉,hK₄,hU,hU1,hrows⟩ :=
    p51e3Rows_of_bootstrap_and_convergence n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨Cw,hCw,hclosure⟩ := exteriorAuxiliaryFamily_bootstrapClosure n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨hδ₁,hδ₁₂,hδ₂⟩ := Bt233.bootstrap_exponents n hn
  obtain ⟨U₀,V₀,hU₀,hU₀1,hV₀,hV₀1,hclosed⟩ := hclosure _ _ hδ₁ hδ₁₂ hδ₂
  let V_E := min V₀ (Real.log 2/(2*C_H*C_P))
  have hCHp : 0 < C_H := by linarith
  have hCPp : 0 < C_P := by linarith
  have hVE : 0 < V_E := lt_min hV₀ (div_pos (Real.log_pos (by norm_num)) (by positivity))
  have hVE1 : V_E ≤ 1 := (min_le_left _ _).trans hV₀1
  refine ⟨C_P,C_B,K₉,K₄,min U U₀,V_E,hCP,hCB,hK₉,hK₄,lt_min hU hU₀,
    (min_le_left _ _).trans hU1,hVE,hVE1,?_⟩
  intro χ a T ha haU hT hTV B F ΩE rE φE
  dsimp only
  intro hConv
  have hsmall : C_P*T ≤ Real.log 2/(2*C_H) := by
    have ht : T ≤ Real.log 2/(2*C_H*C_P) := hTV.trans (min_le_right _ _)
    have hh := mul_le_mul_of_nonneg_left ht hCPp.le
    have he : C_P*(Real.log 2/(2*C_H*C_P)) = Real.log 2/(2*C_H) := by field_simp
    rwa [he] at hh
  apply hrows χ a T Cw (1+Elem.b0c n^2/3) (1+2*Elem.b0c n^2/3) V_E
    ha (haU.trans (min_le_left _ _)) hT (hTV.trans hVE1) hTV hsmall
    hδ₁ hδ₁₂ hδ₂ B F ΩE rE φE
  · intro ε hε hεin
    exact hclosed a ε T hε hεin (haU.trans (min_le_right _ _)) hT
      (hTV.trans (min_le_left _ _)) B F
  · exact hConv

end CriticalCollapse.ExtOwnerC
