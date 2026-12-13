module

public import CriticalCollapse.Proofs.B03265.ThirdRoute

@[expose] public section
namespace CriticalCollapse.B03265
open Set YClass Gt18L2 Core239 Rho254 Rho260 ReadyD179 C3xCont212
open GtCt14 GtCore148 Loc4 Loc4b Loc4Tame157 Flat Abel ZClass CentreExt
open DoubleNull SmallSet2.Unique
open _root_.CriticalCollapse.Inv

/-- Graph node C3-CT-MAIN: the Banach fixed point has the prescribed affine
third-order trace radius; its gauge conversion is C³ on the capped
closed triangle, unique among C² developments, and satisfies the
source C3-X(a)-(c) estimates. -/
theorem c3CtMain (Λ α M : ℝ) (hΛ : Λ < 0)
    (hα : 1/2 < α ∧ α < 1) :
    ∀ (M3 ρ : ℝ) (φ : ℝ → ℝ), 0 < ρ → MemY3 α ρ φ →
      yNorm α ρ φ ≤ M → y3Norm α ρ φ ≤ M3 →
      let δ := rhoC3Delta Λ α M ρ
      let V := rhoC3VStar Λ α M ρ
      let K := Inv216.ballRadius α (cE*M)
      let R := thirdRadius Λ α M M3
      0 < rhoC3V0 Λ α M ∧ 0 < V ∧ V ≤ 2*ρ ∧
      K = 9*cE*Inv216.cA2 α*M+1 ∧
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
        V ≤ h δ ∧ ContDiffOn ℝ 4 h (Icc 0 δ) ∧
        IsDevelopment 3 Λ (V/2) φ (centreTriangle 0 V) Ωm rm φm ∧
        (∀ Ω' r' φ', IsDevelopment 2 Λ (V/2) φ
          (centreTriangle 0 V) Ω' r' φ' →
          EqOn (GtMisc.fieldTuple Ωm rm φm) (GtMisc.fieldTuple Ω' r' φ')
            (centreTriangle 0 V)) ∧
        0 < g V ∧ g V ≤ δ ∧
        F ∈ thirdTraceBall (α-1/2) (g V) K R (φ 0) ∧
        (∀ s ∈ Icc 0 (g V), φm (h s,h s) = F s) ∧
        EqOn (fun p : ℝ × ℝ => φm (h (p.2-p.1),h (p.2+p.1))) X.2.2
          (deltaJ 0 (g V)) ∧
        (let a := g V
         kappa2 0 a F ≤ K ∧ etaJ 0 a α 2 F ≤ K ∧
         ContDiffOn ℝ 4 X.1 (deltaJ 0 a) ∧
         ContDiffOn ℝ 3 X.2.1 (deltaJ 0 a) ∧
         ContDiffOn ℝ 3 X.2.2 (deltaJ 0 a) ∧
         zThree α (deltaJ 0 a) X < ⊤ ∧
         topTripleNorm 3 (deltaJ 0 a) X + (zThree α (deltaJ 0 a) X).toReal ≤
           tThreeStar Λ α (kappa2 0 a F) (etaJ 0 a α 2 F)
             (kappa3 0 a F) (etaJ 0 a α 3 F) ∧
         x3AlphaNorm α 0 a X.2.2 ≤ bigL2 Λ (kappa2 0 a F) +
           tThreeStar Λ α (kappa2 0 a F) (etaJ 0 a α 2 F)
             (kappa3 0 a F) (etaJ 0 a α 3 F) ∧
         fieldCombinedSemi 4 (α-1/2) α (deltaJ 0 a) X.1 +
           fieldCombinedSemi 3 (α-1/2) α (deltaJ 0 a) X.2.1 ≤
           tThreeStar Λ α (kappa2 0 a F) (etaJ 0 a α 2 F)
             (kappa3 0 a F) (etaJ 0 a α 3 F) ∧
         ContDiffOn ℝ 3 (sideS (SmallSet2.Unique.scalarSource 0 a X)) (deltaJ 0 a) ∧
         zTop 3 α (deltaJ 0 a) (sideS (SmallSet2.Unique.scalarSource 0 a X)) < ⊤ ∧
         x3AlphaNorm α 0 a (sideS (SmallSet2.Unique.scalarSource 0 a X)) ≤
           cSN3 Λ α (kappa2 0 a F) (etaJ 0 a α 2 F) (kappa3 0 a F) (etaJ 0 a α 3 F) *
             a^(1-(α-1/2)) ∧
         cSN3 Λ α (kappa2 0 a F) (etaJ 0 a α 2 F) (kappa3 0 a F) (etaJ 0 a α 3 F) *
             a^(1-(α-1/2)) ≤
           cSN3 Λ α (kappa2 0 a F) (etaJ 0 a α 2 F) (kappa3 0 a F) (etaJ 0 a α 3 F) *
             a^((1-α)/2) ∧
         zTwo α (deltaJ 0 a) X ≤
           ENNReal.ofReal (z2Star Λ α (kappa2 0 a F) (etaJ 0 a α 2 F))) ∧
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
  obtain ⟨hV0,hV,hVρ,hK,hreach,hC4,hdev,huniq,hg0,hgδ,hFlow,htrace,hback,hest⟩ := hFP
  have hF3 : F ∈ thirdTraceBall (α-1/2) (Function.invFunOn
      (fun s => 2*toNullField X.1 (0,s)) (Icc 0 (rhoC3Delta Λ α M ρ))
      (rhoC3VStar Λ α M ρ)) (Inv216.ballRadius α (cE*M))
      (thirdRadius Λ α M M3) (φ 0) :=
    thirdTraceBall_restrict hg0 hgδ hF
  refine ⟨hV0,hV,hVρ,hK,F,X,hF,hX,hfix,hreach,hC4,hdev,huniq,
    hg0,hgδ,hF3,htrace,hback,hest,?_⟩
  intro W Ω' r' φ' hdev'
  exact c3CtMain_commonTriangle hdev hdev'

end CriticalCollapse.B03265
