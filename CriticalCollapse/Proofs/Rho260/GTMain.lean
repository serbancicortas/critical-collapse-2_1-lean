module

public import CriticalCollapse.Proofs.Rho260.Restricted
public import CriticalCollapse.Proofs.Rho260.Uniqueness

@[expose] public section
namespace CriticalCollapse.Rho260
open Set YClass GAb1 GtCt14 Loc4 Abel GtCore148 ReadyD179 Ctr220 Core239
open CentreExt SmallSet2.Unique DoubleNull Rho254
open _root_.CriticalCollapse.Inv

/-- Graph node GT-CT-MAIN (556–563;
,224–241): the unique classical C2 RC model development
on the full rho-capped triangle, with the precise restricted centre trace,
its C2,beta bound and the uniform X_alpha bound in its centre gauge.
The free constants depend only on Lambda, alpha, M; no strict positivity
of M is assumed beyond what the actual datum norm implies. -/
theorem gtCtMain (Λ α : ℝ) (hΛ : Λ < 0)
    (hα : 1 / 2 < α ∧ α < 1) (M : ℝ) :
    ∀ (ρ : ℝ) (φd : ℝ → ℝ), 0 < ρ → ρ ≤ 1 → MemY α ρ φd → yNorm α ρ φd ≤ M →
      let δ := deltaStar Λ α (5 / 2 * M)
      let β := α - 1 / 2
      let K := Inv216.ballRadius α (5 / 2 * M)
      0 < v0 Λ α M ∧ 0 < vStar Λ α M ρ ∧ vStar Λ α M ρ ≤ 2 * ρ ∧ vStar Λ α M ρ ≤ v0 Λ α M ∧
      K = Inv216.cA2 α * (45 / 2) * M + 1 ∧
      ∃ (F : ℝ → ℝ) (X : Triple), F ∈ traceBall β δ K (φd 0) ∧ X ∈ classUJ Λ F 0 δ ∧
        let r := toNullField X.1
        let h := fun s => 2 * r (0, s)
        let hi := Function.invFunOn h (Icc 0 δ)
        let rm := fun p : ℝ × ℝ => r (hi p.1, hi p.2)
        let φm := fun p : ℝ × ℝ => toNullField X.2.2 (hi p.1, hi p.2)
        let Ωm := fun p : ℝ × ℝ => Real.exp (toNullField X.2.1 (hi p.1, hi p.2)) /
          (derivWithin h (Icc 0 δ) (hi p.1) * derivWithin h (Icc 0 δ) (hi p.2))
        v0 Λ α M ≤ h δ ∧
        IsDevelopment 2 Λ (h δ / 2) (ext2 ρ φd) (centreTriangle 0 (h δ)) Ωm rm φm ∧
        IsDevelopment 2 Λ (vStar Λ α M ρ / 2) φd (centreTriangle 0 (vStar Λ α M ρ)) Ωm rm φm ∧
        (∀ Ω' r' φ', IsDevelopment 2 Λ (vStar Λ α M ρ / 2) φd
          (centreTriangle 0 (vStar Λ α M ρ)) Ω' r' φ' →
          EqOn (GtMisc.fieldTuple Ωm rm φm) (GtMisc.fieldTuple Ω' r' φ')
            (centreTriangle 0 (vStar Λ α M ρ))) ∧
        0 < hi (vStar Λ α M ρ) ∧ hi (vStar Λ α M ρ) ≤ δ ∧
        F ∈ traceBall β (hi (vStar Λ α M ρ)) K (φd 0) ∧
        (∀ s ∈ Icc 0 (hi (vStar Λ α M ρ)), φm (h s,h s) = F s) ∧
        MemXAlpha α (hi (vStar Λ α M ρ)) X.2.2 ∧
        xAlphaNorm α (hi (vStar Λ α M ρ)) X.2.2 ≤ bigL2 Λ K + z2Star Λ α K K ∧
        EqOn (fun p : ℝ × ℝ => φm (h (p.2-p.1),h (p.2+p.1))) X.2.2
          (deltaJ 0 (hi (vStar Λ α M ρ))) := by
  intro ρ φd hρ hρ1 hφ hφM
  have hM : 0 ≤ M := yNorm_nonneg.trans hφM
  obtain ⟨hv0,h⟩ := gtCtMainRhoExtension_restricted Λ α hΛ hα M hM
  have hh := h ρ φd hρ hρ1 hφ hφM
  dsimp only at hh ⊢
  obtain ⟨hvs,hvsρ,hvsv0,hK,F,X,hF,hX,hreach,hdev,hrest,ht⟩ := hh
  refine ⟨hv0,hvs,hvsρ,hvsv0,hK,F,X,hF,hX,hreach,hdev,hrest,?_,ht⟩
  intro Ω' r' φ' hd'
  exact modelDevelopment_unique hrest hd'

end CriticalCollapse.Rho260
