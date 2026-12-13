module

public import CriticalCollapse.Proofs.B03265.ThirdRun
public import CriticalCollapse.Proofs.B03265.ThirdRestriction

@[expose] public section
namespace CriticalCollapse.B03265
open Set YClass Gt18L2 Core239 Rho254 Rho260 ReadyD179 C3xCont212
open GtCt14 GtCore148 Loc4 Loc4b Loc4Tame157 Flat Abel ZClass CentreExt
open DoubleNull SmallSet2.Unique
open _root_.CriticalCollapse.Inv

/-- Graph node C3-CT-MAIN/route-banach: the fixed point of the extended datum lies
in the source third-order ball and gives the C³ model development on
the capped triangle, with agreement against every C² development of
the same datum on the common triangle. -/
theorem c3CtMainRouteBanach (Λ α M : ℝ) (hΛ : Λ < 0)
    (hα : 1/2 < α ∧ α < 1) :
    ∀ (M3 ρ : ℝ) (φ : ℝ → ℝ), 0 < ρ → MemY3 α ρ φ →
      yNorm α ρ φ ≤ M → y3Norm α ρ φ ≤ M3 →
      let δ := rhoC3Delta Λ α M ρ
      let V := rhoC3VStar Λ α M ρ
      let K := Inv216.ballRadius α (cE*M)
      let R := thirdRadius Λ α M M3
      0 < V ∧ V ≤ 2*ρ ∧
      ∃ (F : ℝ → ℝ) (X : Triple),
        F ∈ thirdTraceBall (α-1/2) δ K R (φ 0) ∧
        X ∈ classUJ Λ F 0 δ ∧
        EqOn F (abelInverse δ (fun v =>
          ext3 (rhoHat ρ) φ (centreConeRadius X v)-centreCorrection δ X v)) (Icc 0 δ) ∧
        let h := fun s => 2*toNullField X.1 (0,s)
        let g := Function.invFunOn h (Icc 0 δ)
        let rm := fun p : ℝ × ℝ => toNullField X.1 (g p.1,g p.2)
        let φm := fun p : ℝ × ℝ => toNullField X.2.2 (g p.1,g p.2)
        let Ωm := fun p : ℝ × ℝ => Real.exp (toNullField X.2.1 (g p.1,g p.2)) /
          (derivWithin h (Icc 0 δ) (g p.1)*derivWithin h (Icc 0 δ) (g p.2))
        IsDevelopment 3 Λ (V/2) φ (centreTriangle 0 V) Ωm rm φm ∧
        (∀ (W : ℝ) (Ω' r' φ' : ℝ × ℝ → ℝ),
          IsDevelopment 2 Λ (W/2) φ (centreTriangle 0 W) Ω' r' φ' →
          EqOn (GtMisc.fieldTuple Ωm rm φm) (GtMisc.fieldTuple Ω' r' φ')
            (centreTriangle 0 (min V W))) := by
  intro M3 ρ φ hρ hφ hφM hφM3
  dsimp only
  obtain ⟨hδ,F,X,hF,hX,hfix,_⟩ :=
    c3CtMainRouteBanach_trace Λ α M hΛ hα M3 ρ φ hρ hφ hφM hφM3
  have hFP := c3CtMainRhoExtension_fixedPoint hΛ hα hρ hφ hφM
    hF.1 hF.2.1 hF.2.2.1 hX hfix
  dsimp only at hFP
  obtain ⟨_,hV,hVρ,_,_,_,hdev,_⟩ := hFP
  refine ⟨hV,hVρ,F,X,hF,hX,hfix,hdev,?_⟩
  intro W Ω' r' φ' hdev'
  exact c3CtMain_commonTriangle hdev hdev'

end CriticalCollapse.B03265
