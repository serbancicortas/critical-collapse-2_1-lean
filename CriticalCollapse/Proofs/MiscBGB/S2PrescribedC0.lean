module

public import CriticalCollapse.Proofs.Prio14.PrescribedC0

@[expose] public section

namespace CriticalCollapse.MiscBGB

open Set B0 B0x287 BdBondi BdFam BnChainA DoubleNull Elem GammaCe Gcc258 Geom Gt36
  LocRi191 NCData RrChainA RrChainC RrChainD Rrx294
open scoped ContDiff

/-- Graph node S2-C0 (BDFAM-CLOSE §2.1). Radius comparison, incoming
radius derivative, gamma-bar, and both scalar rows on one prescribed
closed strip with the curve-data coefficient standing. -/
theorem s2C0_on_prescribed_background (n : ℕ) (hn : 4 ≤ n) (Λ A κ : ℝ)
    (hΛ : Λ < 0) (hA : 0 < A) :
    ∃ U > 0, U ≤ 1 ∧ ∃ e > 0, e ≤ 1/16 ∧ ∃ CG ≥ (1 : ℝ), ∀ uIn ∈ Ico (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1,
      ∀ (Ωb rb φb : ℝ × ℝ → ℝ),
      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb ∧
        (∀ k : ℕ,
          ContDiffOn ℝ k (paperLapse n Ωb) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => rb (toUV n p)) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => φb (toUV n p)) (b0D uIn)) ∧
        ∀ u ∈ Ico uIn 0,
          rb (u,b0VGamma n u) = 0 ∧
          hawkingMass Λ (b0P n uIn V0) Ωb rb (u,b0VGamma n u) = 0 ∧
          φb (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
          partialV (b0P n uIn V0) rb (u,b0VGamma n u) /
            (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) →
      (∀ p ∈ regionExt uIn V0,
        κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) rb p ∧
        0 < κ/4*|p.1|^(b0c n^2+2)) →
      HasCurveCData (b0c n) Λ uIn (regionI (b0c n) Λ uIn) A (paperLapse n Ωb)
        (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
      ∀ eps : ℝ, 0 < eps → eps ≤ e → eps < eps1 uIn →
      let c := b0c n
      let t := uEps eps
      let v := epsilonSeam c Λ eps
      let vE := epsilonVSeam n c Λ eps
      ∃ (D : NonCollapsingInteriorData t eps Λ) (E : NonCollapsingExteriorData D v vE V0),
      ∃ vStar ∈ Ioo v 0, ∃ O G R P : ℝ → ℝ,
        O t = 1 ∧
        (∀ z ∈ Icc (b0VGamma n t) V0, R z = rb (t,z) ∧ P z = (1-eps)*φb (t,z)) ∧
        (∀ z ∈ Ico (b0VGamma n t) 0, G z =
          2*(n : ℝ)*|z|^((2*n-1 : ℕ) : ℝ)*O (inverseOutgoingChart n z)) ∧
        let H := bnc01CommonCoordinate n vStar
        let X := H V0
        let F := Function.invFunOn H (Icc (b0VGamma n t) V0)
        let XL := fun x => (R (F x),Real.log (derivWithin F (Icc t X) x*G (F x)),P (F x))
        let a := fun u => -((1-eps)*c)*Real.log (-u)
        ∃ d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X) centerLine a
          (fun p => Real.exp (mixedDatum t a XL p).2.1)
          (fun p => (mixedDatum t a XL p).1)
          (fun p => (mixedDatum t a XL p).2.2),
        let K := fun p : ℝ × ℝ => (p.1,H p.2)
        let S := strip2 uIn t vE
        IsMaximalBackwardDevelopment d ∧
        H vE = v ∧
        firstStrip c Λ uIn eps ⊆ d.domain ∧
        IsDoubleNullSolution 3 Λ (firstStrip c Λ uIn eps) d.lapse d.radius d.scalar ∧
        S ⊆ K ⁻¹' d.domain ∧ S ⊆ E.domainEps ∧
        (∀ p ∈ S,
          E.OmegaEpsSq p = d.lapse (K p)*derivWithin H (Icc vE 0) p.2 ∧
          E.radiusEps p = d.radius (K p) ∧ E.phiEps p = d.scalar (K p)) ∧
        D.domain = b0D uIn ∧ D.OmegaSq = paperLapse n Ωb ∧
        D.radius = (fun p => rb (toUV n p)) ∧ D.phi = (fun p => φb (toUV n p)) ∧
        E.domain = b0P n uIn V0 ∧ E.OmegaSq = Ωb ∧ E.radius = rb ∧ E.phi = φb ∧
        let a0 := c^2
        let m := (n : ℝ)
        let T := |uEps eps|
        let γ := fun x => E.OmegaSq (uEps eps,x)/partialV E.domain E.radius (uEps eps,x)
        let w := tildeV eps a0 T γ
        let wE := w vE
        let fi := Function.invFunOn w (Icc vE 0)
        let Dw := strip2 uIn (uEps eps) wE
        let rw := fun p : ℝ × ℝ => E.radiusEps (p.1,fi p.2)
        let φw := fun p : ℝ × ℝ => E.phiEps (p.1,fi p.2)
        ∀ p ∈ Dw,
          (4:ℝ)⁻¹ * |p.1| ≤ rw p ∧ rw p ≤ 4 * |p.1| ∧
          |partialU Dw rw p| ≤ 1 ∧ |bondiGammabar Dw rw p| ≤ 2 ∧
          |partialV Dw φw p| ≤ CG * (|p.1|^(a0+1)+|p.2|^(m-1)*|p.1|^(-(1:ℝ)/2)) ∧
          |partialU Dw φw p| ≤ CG*|p.1|^(-1:ℝ) := by
  obtain ⟨U,hU,hU1,e,he,he16,CG,hCG,run⟩ :=
    Prio14.s2C0_on_prescribed_background_of_curve_data n hn Λ A hΛ hA
  refine ⟨U/2,half_pos hU,(half_lt_self hU).le.trans hU1,
    e/2,half_pos he,(half_lt_self he).le.trans he16,CG,hCG,?_⟩
  intro uIn hu V0 hV0 Ωb rb φb hBG hExt hData eps heps heBound heAdmissible c t v vE
  have huOpen : uIn ∈ Ioo (-U) 0 :=
    ⟨(neg_lt_neg (half_lt_self hU)).trans_le hu.1,hu.2⟩
  have heOpen : eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)) :=
    ⟨heps,lt_min (heBound.trans_lt (half_lt_self he)) heAdmissible⟩
  have hCenter :=
    (NonColl.nonCollapsingDataDefinition_smoothPaperBackground hn hΛ hu.2 hV0.1 hBG).2
  obtain ⟨D,E,vStar,hvStar,O,G,R,P,hO,hTrace,hG,d,hMax,hSeam,hFirst,hFirstSol,
    hSecond,hSecondE,hFields,hDD,hDO,hDR,hDP,hED,hEO,hER,hEP,
    hC0,_hOpenSol,_hSol,_hPhi,_hLog,_hR,hS1,_hRows⟩ :=
    run uIn huOpen V0 hV0 κ Ωb rb φb hBG hExt hCenter hData eps heOpen
  refine ⟨D,E,vStar,hvStar,O,G,R,P,hO,hTrace,hG,d,hMax,hSeam,hFirst,hFirstSol,
    hSecond,hSecondE,hFields,hDD,hDO,hDR,hDP,hED,hEO,hER,hEP,?_⟩
  intro a0 m T γ w wE fi Dw rw φw p hp
  obtain ⟨hrlo,hrhi,hru,hgb,hG1⟩ := hC0 p hp
  exact ⟨hrlo,hrhi,hru,hgb,hG1,hS1 p hp⟩

end CriticalCollapse.MiscBGB
