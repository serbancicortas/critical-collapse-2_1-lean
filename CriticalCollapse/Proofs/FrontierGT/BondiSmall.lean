module

public import CriticalCollapse.Proofs.FrontierNC.Endpoint
public import CriticalCollapse.Proofs.BdFam.KCore

@[expose] public section
namespace CriticalCollapse.FrontierGT

open Set B0 B0x287 BnChainA Elem GammaCe Gcc258 Geom Gt36 LocRi191 NCData RrChainA RrChainC RrChainD Rrx294
open scoped ContDiff

/-- Graph node BD-B (P65-BONDI-DIFFS L.154): on the source endpoint,
the eight Bondi differences satisfy the improvement for each u in the
small-|u| range, using the same coefficient as the landed BD-AT0. -/
theorem bdB (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ)
    (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, e ≤ 1/16 ∧ ∃ C₈ > (0 : ℝ), ∀ eta : ℝ, ∀ uIn ∈ Ico (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1,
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
        let B := regionIIV n c Λ uIn ∪ coneC0Minus uIn
        ∀ u ∈ Icc uIn t, |u|^eta ≤ eps/C₈ → ∀ q : MiscBGB.KFamily,
          |q.value Dw Ωw rw φw (u,0) - q.scale eps * q.value B Ωb rb φb (u,0)| ≤
            eps * |u|^(-q.weight-eta) := by
  obtain ⟨U,hU,e,he,he16,C₈,hC₈,hEndpoint⟩ := FrontierNC.bdAt0 n hn Λ hΛ
  refine ⟨U,hU,e,he,he16,C₈,hC₈,?_⟩
  intro eta uIn huIn V0 hV0 Ωb rb φb hBG hExt eps heps heCut heIn c t v vE
  obtain ⟨D,E,vStar,hStar,O,G,R,P,hO,hTrace,hG,d,hMax,hSeam,hFirst,hFirstSol,
    hStrip,hStripE,hMatch,hDD,hDO,hDR,hDP,hED,hEO,hER,hEP,hAt0⟩ :=
    hEndpoint uIn huIn V0 hV0 Ωb rb φb hBG hExt eps heps heCut heIn
  refine ⟨D,E,vStar,hStar,O,G,R,P,hO,hTrace,hG,d,hMax,hSeam,hFirst,hFirstSol,
    hStrip,hStripE,hMatch,hDD,hDO,hDR,hDP,hED,hEO,hER,hEP,?_⟩
  intro a0 T γ w wE fi Dw Ωw rw φw B u hu hsmall q
  exact BdFam.bdB_scalar (abs_pos.mpr (hu.2.trans_lt (uEps_neg heps)).ne) hC₈
    (MiscBGB.scale_abs_le_one q heps.le (heCut.trans (he16.trans (by norm_num))))
    (hAt0 u hu q) hsmall

end CriticalCollapse.FrontierGT
