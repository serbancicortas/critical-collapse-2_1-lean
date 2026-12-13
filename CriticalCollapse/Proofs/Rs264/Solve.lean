module

public import CriticalCollapse.Proofs.Rs264.Cone

@[expose] public section
namespace CriticalCollapse.Rs264
open Set YClass Rho254 CentreExt

/-- Graph node GT-CT-RS: restrict the actual datum to min(1,rho),
then apply landed MAIN with the rho-independent radius chosen before rho. -/
theorem gtCtRs_modelSolve {Λ α M ρ : ℝ} {f : ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α ∧ α < 1) (hρ : 0 < ρ)
    (hY : MemY α ρ f) (hM : yNorm α ρ f ≤ M) :
    let V := vStar Λ α M (min 1 ρ)
    0 < V ∧ ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDevelopment 2 Λ (V/2) f (centreTriangle 0 V) Ω r φ := by
  dsimp only
  have hc : 0 < min 1 ρ := lt_min one_pos hρ
  have hres := memY_restrict hY hc (min_le_right _ _)
  have hh := Rho260.gtCtMain Λ α hΛ hα M (min 1 ρ) f hc
    (min_le_left _ _) hres.1 (hres.2.trans hM)
  dsimp only at hh
  obtain ⟨_,hv,_,_,_,F,X,_,_,_,_,hdev,_⟩ := hh
  exact ⟨hv,_,_,_,hdev⟩

end CriticalCollapse.Rs264
