module

public import CriticalCollapse.Proofs.ExtOwnerC.BaseFromBootstrap
public import CriticalCollapse.Proofs.ExtOwnerC.Fdb
public import CriticalCollapse.Proofs.ExtOwnerC.H4
public import CriticalCollapse.Proofs.ExtOwnerC.H11

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set P51x289 P5a288

/-- Graph nodes P51E3-BASE/RPOS/FDB/H9/H4/H11 (P51-E3-ROWS L120–253):
all six complete source conclusions for the actual limit, with every
internal row predecessor instantiated. Only complete auxiliary bootstrap
closure and complete convergence remain open. The coefficients and
common positive cutoff are chosen before the domain, family and limit;
top mixed derivatives retain the classical u-slice witnesses. -/
theorem p51e3Rows_of_bootstrap_and_convergence
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ C_P C_B K₉ : ℝ, ∃ K₄ : ℕ → ℝ, ∃ U : ℝ,
      1 ≤ C_P ∧ 1 ≤ C_B ∧ 0 < K₉ ∧ (∀ j, 0 < K₄ j) ∧ 0 < U ∧ U ≤ 1/2 ∧
    ∀ χ a T Cw δ₁ δ₂ V_E : ℝ, a < 0 → |a| ≤ U → 0 < T → T ≤ 1 →
    T ≤ V_E → C_P*T ≤ Real.log 2/(2*C_H) →
    1 < δ₁ → δ₁ < δ₂ → δ₂ < Elem.b0c n^2+1 →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    ∀ ΩE rE φE : ℝ × ℝ → ℝ,
    let w := Elem.b0c n^2+1
    (hBootstrapClosure : ∀ ε : ℝ, 0 < ε → ε < -a →
      let D := exteriorAux a ε T
      let ψ := Ren227.renormalizedScalarField k B.domain B.scalar (F.scalar ε)
      D ⊆ D ∧
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] (F.radius ε)) (u,V)-((partialV B.domain)^[i+1] B.radius) (u,0)| ≤ V*|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
        |((partialV D)^[i] (fun p => Real.log (F.lapse ε p))) (u,V)-
          ((partialV B.domain)^[i] (fun p => Real.log (B.lapse p))) (u,0)| ≤ V*|u|^((i:ℝ)*w+δ₂) ∧
        exteriorFluxU D ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        exteriorEnergyV D ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w)) ∧
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] (F.radius ε)) (u,V)-((partialV B.domain)^[i+1] B.radius) (u,0)| ≤ Cw*V*|u|^(((i:ℝ)+2)*w+1) ∧
        |((partialV D)^[i] (fun p => Real.log (F.lapse ε p))) (u,V)-
          ((partialV B.domain)^[i] (fun p => Real.log (B.lapse p))) (u,0)| ≤ Cw*V*|u|^(((i:ℝ)+1)*w) ∧
        exteriorFluxU D ψ (-ε) i (u,V) ≤ Cw*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        exteriorEnergyV D ψ (-ε) i (u,V) ≤ Cw*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        |Cm232.renormalizedForcing (Icc a (-ε)) D (F.radius ε) ψ i (u,V)| ≤
          Cw*V*|u|^(((i:ℝ)+2)*w-1))) →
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
  obtain ⟨C_P,C_B,U,hCP,hCB,hU,hU1,hbase⟩ :=
    p51e3Base_of_bootstrap_and_convergence n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨K₉,hK₉,h9⟩ := p51e3H9_of_inputs n k Λ κ C_B hCB
  obtain ⟨K₄,hK₄,h4⟩ := p51e3H4_of_inputs n k Λ κ C_B hCB
  let U_r := min (1/2) ((4*C_B)^(-(1/(Elem.b0c n^2+1))))
  have hUr : 0 < U_r := lt_min (by norm_num)
    (Real.rpow_pos_of_pos (by linarith : 0 < 4*C_B) _)
  refine ⟨C_P,C_B,K₉,K₄,min U U_r,hCP,hCB,hK₉,hK₄,lt_min hU hUr,
    (min_le_left _ _).trans hU1,?_⟩
  intro χ a T Cw δ₁ δ₂ V_E ha haU hT hT1 hVE hsmall hδ₁ hδ₁₂ hδ₂ B F ΩE rE φE
  dsimp only
  intro hClosure hConv
  have haU' : |a| ≤ U := haU.trans (min_le_left _ _)
  have hcut : |a| ≤ U_r := haU.trans (min_le_right _ _)
  have ha1 : |a| ≤ 1 := (haU'.trans hU1).trans (by norm_num)
  have hB := hbase χ a T Cw δ₁ δ₂ ha haU' hT hT1 hsmall hδ₁ hδ₁₂ hδ₂ B F ΩE rE φE hClosure hConv
  exact ⟨hB,P51x289.p51e3Rpos_of_inputs n k κ C_B a T hCB hcut ΩE rE φE hB,
    p51e3Fdb_of_inputs n k Λ κ C_B a T hCB hT hcut ΩE rE φE hConv.1 hB,
    h9 a T ha hT hcut ΩE rE φE hConv.1 hB,
    h4 a T ha hT hcut ΩE rE φE hConv.1 hB,
    p51e3H11_of_inputs n k Λ κ C_H C_B V_E χ hCH hCB ha ha1 hT hVE B F ΩE rE φE hB hConv⟩

end CriticalCollapse.ExtOwnerC
