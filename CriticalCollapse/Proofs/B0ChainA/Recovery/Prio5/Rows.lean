module

public import CriticalCollapse.Proofs.ExtOwnerC.RowsFromConvergence
public import CriticalCollapse.Proofs.ExtOwnerD.DerivedRows

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio5
open Set P51x289

/-- Graph node P51E3: all thirteen
rows and the three top u-slice derivative identities from the complete
convergence-and-limit-solution predecessor. Auxiliary bootstrap closure,
BASE and every row estimate are supplied internally. Constants precede
all cones, backgrounds, families and selected limits. The conclusion is
exactly the graph conclusion, without the three additional continuity
clauses in ExtOwnerD.DerivedRows (audit 38-ExtOwnerD). -/
theorem p51e3_of_full_convergence
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ U_E V_E C : ℝ, 0 < U_E ∧ 0 < V_E ∧ 1 ≤ C ∧
    ∀ uIn V₀ : ℝ, |uIn| ≤ U_E → uIn < 0 → 0 < V₀ → V₀ ≤ V_E →
    ∀ B : ExteriorBackground k n Λ κ C_H uIn,
    ∀ F : ExteriorAuxiliaryFamily B V₀,
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let D := exterior uIn V₀
    let I := Ico uIn 0
    let w := Elem.b0c n^2+1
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
        (((partialV D)^[k] (Ode4.bn08RadiusSource Λ Ω2 r)) p) I p.1) := by
  obtain ⟨C_P,C_B,K₉,K₄,U,Vstar,hCP,hCB,_hK₉,_hK₄,hU,_hU1,hVstar,_hV1,hbase⟩ :=
    ExtOwnerC.p51e3Rows_of_convergence n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨U_E,V_E,C,hUE,hVE,hC,hUeq,hVeq,hrows⟩ :=
    ExtOwnerD.p51e3_of_base_and_limit n k Λ κ C_H U Vstar C_P C_B
      hCH hU hVstar (by linarith) hCB
  refine ⟨U_E,V_E,C,hUE,hVE,hC,?_⟩
  intro uIn V₀ huIn hu hV₀ hV B F Ω2 r φ
  dsimp only
  intro hConv
  have huU : |uIn| ≤ U := by
    rw [hUeq] at huIn
    exact huIn.trans (min_le_left _ _)
  have hVV : V₀ ≤ Vstar := by
    rw [hVeq] at hV
    exact hV.trans (min_le_left _ _)
  have hBase := (hbase ((Elem.b0c n^2+1)/6) uIn V₀ hu huU hV₀ hVV
    B F Ω2 r φ hConv).1
  have h := hrows uIn V₀ huIn hu hV₀ hV B F Ω2 r φ hBase hConv
  exact ⟨h.1,h.2.1⟩

end CriticalCollapse.B0ChainARecovery.Prio5
