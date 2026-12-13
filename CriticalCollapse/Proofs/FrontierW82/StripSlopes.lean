module

public import CriticalCollapse.Proofs.FrontierRR.SecondStrip
public import CriticalCollapse.Proofs.FrontierW80.StripC0
public import CriticalCollapse.Proofs.BdBondi.Identities
public import CriticalCollapse.Proofs.BondiConv2.Formulas
public import CriticalCollapse.Proofs.FrontierNC.Width
public import CriticalCollapse.Proofs.BdSmall2.BdSmall
public import CriticalCollapse.Proofs.RrChainC.ComparabilityClosed
public import CriticalCollapse.Proofs.MiscBGB.S2PrescribedCanonical

@[expose] public section
namespace CriticalCollapse.FrontierW82

open Set B0 B0x287 BdBondi BdFam BnChainA DoubleNull Elem GammaCe Gcc258 Geom Gt36
  LocRi191 NCData RrChainA RrChainC RrChainD Rrx294
open scoped ContDiff

/-- Graph node S2-SLOPE-E (BDFAM-CLOSE L.82–105).
The epsilon-side slopes of the Bondi families on the closed prescribed
strip have the common weight `|u|⁻¹⁰⁰`, and the slope of the radial
null scalar has weight `|u|⁻⁸`. -/
theorem s2SlopeE (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ)
    (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∃ e > 0, e ≤ 1/16 ∧ ∃ C > (0 : ℝ), ∀ uIn ∈ Ico (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1,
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
        kappaLN n (b0c n) Λ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) rb p ∧
        0 < kappaLN n (b0c n) Λ/4*|p.1|^(b0c n^2+2)) →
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
        let T := |uEps eps|
        let γ := fun x => E.OmegaSq (uEps eps,x)/partialV E.domain E.radius (uEps eps,x)
        let w := tildeV eps a0 T γ
        let wE := w vE
        let fi := Function.invFunOn w (Icc vE 0)
        let Dw := strip2 uIn (uEps eps) wE
        let Ωw := fun p : ℝ × ℝ => E.OmegaEpsSq (p.1,fi p.2)*
          Real.exp (-coneLogJacobian E a0 (fi p.2))
        let rw := fun p : ℝ × ℝ => E.radiusEps (p.1,fi p.2)
        let φw := fun p : ℝ × ℝ => E.phiEps (p.1,fi p.2)
        ∀ p ∈ Dw,
          (∀ q : KFamily,
            |partialV Dw (q.value Dw Ωw rw φw) p| ≤ C * |p.1| ^ (-100 : ℝ)) ∧
          |partialV Dw (KFamily.value .radialNull Dw Ωw rw φw) p| ≤
            C * |p.1| ^ (-8 : ℝ) := by
  obtain ⟨U, hU, hU₁, e, he, he₁, C, hC, run⟩ :=
    MiscBGB.s2SlopeE_on_canonical_background n hn Λ hΛ
  refine ⟨U, hU, hU₁, e, he, he₁, C, hC, ?_⟩
  intro uIn hu V0 hV0 Ωb rb φb hBg hExt eps heps heCut heIn c t v vE
  obtain ⟨D, E, vStar, hvStar, O, G, R, P, hO, hTrace, hG, d, hMax, hSeam,
    hFirst, hFirstSol, hSecond, hSecondE, hFields, hDD, hDO, hDR, hDP,
    hED, hEO, hER, hEphi, hSlope⟩ :=
    run uIn hu V0 hV0 Ωb rb φb hBg hExt eps heps heCut heIn
  refine ⟨D, E, vStar, hvStar, O, G, R, P, hO, hTrace, hG, d, hMax, hSeam,
    hFirst, hFirstSol, hSecond, hSecondE, hFields, hDD, hDO, hDR, hDP,
    hED, hEO, hER, hEphi, ?_⟩
  intro a0 T γ w wE fi Dw Ωw rw φw p hp
  obtain ⟨hFamilies, hNull⟩ := hSlope p hp
  refine ⟨?_, hNull⟩
  intro q
  cases q with
  | gamma i => exact (hFamilies (.gamma i)).2.2
  | gammabar j => exact (hFamilies (.gammabar j)).2.2
  | scalar j => exact (hFamilies (.scalar j)).2.2
  | radialNull => exact (hFamilies .radialNull).2.2

end CriticalCollapse.FrontierW82
