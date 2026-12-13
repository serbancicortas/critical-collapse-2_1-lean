module

public import CriticalCollapse.Proofs.Rho260.GTMain
public import CriticalCollapse.Proofs.Rho260.Ext2Linear

@[expose] public section
namespace CriticalCollapse.Rho260
open Set YClass GAb1 GtCt14 Loc4 Abel GtCore148 ReadyD179 Ctr220 Core239
open CentreExt SmallSet2.Unique DoubleNull Rho254
open _root_.CriticalCollapse.Inv

/-- Graph node GT-CT-MAIN#rho-extension (177–247):
all four source clauses directly in order: the linear quadratic extension and
its exact bounds, the rho-free domain condition, the full restricted model
solution with centre and X_alpha bounds, and the prescribed radius constant. -/
theorem gtCtMainRhoExtension (Λ α : ℝ) (hΛ : Λ < 0)
    (hα : 1/2 < α ∧ α < 1) (M : ℝ) :
    (∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      (∀ f : ℝ → ℝ, MemY α ρ f →
        MemY α 1 (ext2 ρ f) ∧ EqOn (ext2 ρ f) f (Icc 0 ρ) ∧
        ckNorm 2 1 (ext2 ρ f) ≤ 5/2*ckNorm 2 ρ f ∧
        ySemi α 1 (ext2 ρ f) ≤ Real.sqrt 2*ySemi α ρ f ∧
        yNorm α 1 (ext2 ρ f) ≤ 5/2*yNorm α ρ f) ∧
      (∀ f g : ℝ → ℝ, ContDiffOn ℝ 2 f (Icc 0 ρ) → ContDiffOn ℝ 2 g (Icc 0 ρ) →
        ∀ a b : ℝ, EqOn (ext2 ρ (fun x => a*f x+b*g x))
          (fun x => a*ext2 ρ f x+b*ext2 ρ g x) (Icc 0 1))) ∧
    (∀ d : ℝ, d ≤ deltaStar Λ α (5/2*M) → 17/32*d ≤ 1) ∧
    (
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
          (deltaJ 0 (hi (vStar Λ α M ρ)))
    ) ∧ Inv216.ballRadius α (5/2*M) = Inv216.cA2 α*(45/2)*M+1 := by
  refine ⟨?_,gtCtMainRhoExtension_domain Λ α M,gtCtMain Λ α hΛ hα M,
    gtCtMainRhoExtension_radius α M⟩
  intro ρ hρ hρ1
  exact ⟨fun f hf => gtCtMainRhoExtension_ext2 (by linarith [hα.1]) hρ hρ1 hf,
    fun f g hf hg a b => ext2_linear hρ hf hg a b⟩

end CriticalCollapse.Rho260
