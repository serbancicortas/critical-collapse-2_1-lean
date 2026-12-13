module

public import CriticalCollapse.Proofs.FrontierW80.StripC0
public import CriticalCollapse.Proofs.RrChainD.GSourceChart

@[expose] public section
namespace CriticalCollapse.FrontierW82

open Set B0 B0x287 BdBondi BdFam BnChainA DoubleNull Elem GammaCe Gcc258 Geom Gt36
  LocRi191 NCData RrChainA RrChainC RrChainD Rrx294
open scoped ContDiff

/-- Graph node BD-R (P65-BONDI-DIFFS L.88–89, BDFAM-CLOSE §2.1).
On the prescribed second strip the radius is uniformly comparable to
`|u|`, including the seam and the outgoing endpoint. -/
theorem bdR (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ)
    (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∃ e > 0, e ≤ 1/16 ∧ ∃ Cᵣ > (0 : ℝ),
    ∀ uIn ∈ Ico (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1,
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
        ∀ p ∈ S, Cᵣ⁻¹ * |p.1| ≤ E.radiusEps p ∧ E.radiusEps p ≤ Cᵣ * |p.1| := by
  obtain ⟨U, hU, hU₁, e, he, he₁, Cᵣ, hCᵣ, Cᵤ, hCᵤ, Cγ, hCγ, Cφ, hCφ, run⟩ :=
    FrontierW80.s2C0 n hn Λ hΛ
  refine ⟨U, hU, hU₁, e, he, he₁, Cᵣ, hCᵣ, ?_⟩
  intro uIn hu V0 hV0 Ωb rb φb hBg hExt eps heps heCut heIn c t v vE
  obtain ⟨D, E, vStar, hvStar, O, G, R, P, hO, hTrace, hG, d, hMax, hSeam,
    hFirst, hFirstSol, hSecond, hSecondE, hFields, hDD, hDO, hDR, hDP,
    hED, hEO, hER, hEphi, hC0⟩ :=
    run uIn hu V0 hV0 Ωb rb φb hBg hExt eps heps heCut heIn
  refine ⟨D, E, vStar, hvStar, O, G, R, P, hO, hTrace, hG, d, hMax, hSeam,
    hFirst, hFirstSol, hSecond, hSecondE, hFields, hDD, hDO, hDR, hDP,
    hED, hEO, hER, hEphi, ?_⟩
  let w := tildeV eps (c^2) |t|
    (fun x => E.OmegaSq (t,x)/partialV E.domain E.radius (t,x))
  have hvE : vE < 0 := SmallB151.coordV_neg E.hvC.2
  have hw := strip2G_actualChartC4 (a := c^2) E hvE hV0.1.le
  have hwZero : w 0 = 0 := by simp [w, tildeV]
  intro p hp
  rw [strip2_eq_prod] at hp
  have hwMem : w p.2 ∈ Icc (w vE) 0 :=
    ⟨hw.strictMonoOn.monotoneOn (left_mem_Icc.mpr hvE.le) hp.2 hp.2.1,
      hwZero ▸ hw.strictMonoOn.monotoneOn hp.2 (right_mem_Icc.mpr hvE.le) hp.2.2⟩
  have hInv : Function.invFunOn w (Icc vE 0) (w p.2) = p.2 :=
    hw.strictMonoOn.injOn.leftInvOn_invFunOn hp.2
  have hStrip : (p.1,w p.2) ∈ strip2 uIn t (w vE) := by
    rw [strip2_eq_prod]
    exact ⟨hp.1, hwMem⟩
  obtain ⟨hLower, hUpper, _⟩ := hC0 (p.1,w p.2) hStrip
  change Cᵣ⁻¹ * |p.1| ≤ E.radiusEps (p.1,Function.invFunOn w (Icc vE 0) (w p.2)) at hLower
  change E.radiusEps (p.1,Function.invFunOn w (Icc vE 0) (w p.2)) ≤ Cᵣ * |p.1| at hUpper
  rw [hInv] at hLower hUpper
  exact ⟨hLower, hUpper⟩

end CriticalCollapse.FrontierW82
