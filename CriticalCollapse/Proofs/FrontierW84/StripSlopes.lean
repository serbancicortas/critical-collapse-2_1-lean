module

public import CriticalCollapse.Proofs.Prio1.C0
public import CriticalCollapse.Proofs.RiiOwnerB.FirstScalarClosedSource
public import CriticalCollapse.Proofs.RiiOwnerB.RadiusClosedSource
public import CriticalCollapse.Proofs.RiiOwnerB.FinalScalarClosedSource
public import CriticalCollapse.Proofs.RiiOwnerB.FinalScalarBoundaryLimit
public import CriticalCollapse.Proofs.RiiOwnerC.ClosedRadiusThird
public import CriticalCollapse.Proofs.RiiOwnerC.ClosedScalarThird
public import CriticalCollapse.Proofs.Energy2.UCVC
public import CriticalCollapse.Proofs.BdBondi.Identities
public import CriticalCollapse.Proofs.RrChainC.ComparabilityClosed
public import CriticalCollapse.Proofs.FrontierNC.Width
public import CriticalCollapse.Proofs.BdSmall2.BdSmall
public import CriticalCollapse.Proofs.FrontierW82.StripSlopes
public import CriticalCollapse.Proofs.Prio14.PrescribedPairedSlopes
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.FrontierW84

open Set B0 B0x287 BdBondi BdFam BnChainA DoubleNull Elem GammaCe Gcc258 Geom Gt36
  LocRi191 MiscBGB NCData RrChainA RrChainC RrChainD Rrx294
open scoped ContDiff

/-- Graph node BD-SLOPE (P65-BONDI-DIFFS L104–117, BDFAM-CLOSE §2.6):
all strip-2 Bondi slopes satisfy the bounds with exponents 20 and 100,
and the radial-null family has its direct exponent 8 bound. -/
theorem bdSlope (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ)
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
        let Db := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0}
        ∃ Ob rb' φb' : ℝ × ℝ → ℝ,
          IsDoubleNullSolution 3 Λ Db Ob rb' φb' ∧
          (∀ p ∈ b0D uIn,
            Ob (toUV n p) = (2*(n:ℝ)*|b0Vchart n p.2|^(2*(n:ℝ)-1)) * D.OmegaSq p ∧
            rb' (toUV n p) = D.radius p ∧ φb' (toUV n p) = D.phi p) ∧
          (∀ p ∈ Dw,
            (∀ q : MiscBGB.KFamily,
              |partialV Dw (q.value Dw Ωw rw φw) p| ≤ C * |p.1| ^ (-20 : ℝ) ∧
              |partialV Dw (q.value Dw Ωw rw φw) p| ≤ C * |p.1| ^ (-100 : ℝ)) ∧
            |partialV Dw (MiscBGB.KFamily.value .radialNull Dw Ωw rw φw) p| ≤
              C * |p.1| ^ (-8 : ℝ)) ∧
          (∀ p ∈ strip2 uIn t vE,
            (∀ q : MiscBGB.KFamily,
              |partialV Db (q.value Db Ob rb' φb') p| ≤ C * |p.1| ^ (-20 : ℝ) ∧
              |partialV Db (q.value Db Ob rb' φb') p| ≤ C * |p.1| ^ (-100 : ℝ)) ∧
            |partialV Db (MiscBGB.KFamily.value .radialNull Db Ob rb' φb') p| ≤
              C * |p.1| ^ (-8 : ℝ)) ∧
          (∀ (u x : ℝ), u ∈ Icc uIn t → x ∈ Icc v 0 →
            let pe := (u, w (coordV n x))
            let pb := (u, coordV n x)
            (∀ q : MiscBGB.KFamily,
              |partialV Dw (q.value Dw Ωw rw φw) pe| +
                |partialV Db (q.value Db Ob rb' φb') pb| ≤ C * |u| ^ (-20 : ℝ) ∧
              |partialV Dw (q.value Dw Ωw rw φw) pe| +
                |partialV Db (q.value Db Ob rb' φb') pb| ≤ C * |u| ^ (-100 : ℝ)) ∧
            |partialV Dw (MiscBGB.KFamily.value .radialNull Dw Ωw rw φw) pe| +
              |partialV Db (MiscBGB.KFamily.value .radialNull Db Ob rb' φb') pb| ≤
              C * |u| ^ (-8 : ℝ)) := by
  obtain ⟨U, hU, hU₁, e, he, he₁, C, hC, run⟩ :=
    Prio14.s2K20_on_prescribed_background n hn Λ hΛ
  refine ⟨U, hU, hU₁, e, he, he₁, C, hC, ?_⟩
  intro uIn hu V0 hV0 Ωb rb φb hBg hExt eps heps heCut heIn c t v vE
  obtain ⟨D, E, vStar, hvStar, O, G, R, P, hO, hTrace, hG, d, hMax, hSeam,
    hFirst, hFirstSol, hSecond, hSecondE, hFields, hDD, hDO, hDR, hDP,
    hED, hEO, hER, hEphi, Ob, rb', φb', hSol, hChart, hSlope⟩ :=
    run uIn hu V0 hV0 Ωb rb φb hBg hExt eps heps heCut heIn
  refine ⟨D, E, vStar, hvStar, O, G, R, P, hO, hTrace, hG, d, hMax, hSeam,
    hFirst, hFirstSol, hSecond, hSecondE, hFields, hDD, hDO, hDR, hDP,
    hED, hEO, hER, hEphi, Ob, rb', φb', hSol, hChart, ?_⟩
  let γ := fun x => E.OmegaSq (t,x) / partialV E.domain E.radius (t,x)
  let w := tildeV eps (c^2) |t| γ
  have hv : v ≤ 0 := by
    change vCurveEps c Λ eps (uEps eps) ≤ 0
    exact (vCurveEps_neg c Λ eps _ hΛ
      (mul_ne_zero (by
        have := heCut.trans he₁
        linarith) (b0Par_c_pos n hn).ne') (uEps_neg heps)).le
  have hvE₀ : vE ≤ 0 := neg_nonpos.mpr (Real.rpow_nonneg (abs_nonneg _) _)
  have hCoord : SurjOn (coordV n) (Icc v 0) (Icc vE 0) := by
    intro V hV
    let x := -|V|^(2*n)
    have hAbs := abs_le_abs_of_nonpos hV.2 hV.1
    refine ⟨x, ⟨?_, neg_nonpos.mpr (pow_nonneg (abs_nonneg V) _)⟩,
      SmallB151.coordV_negPow (by omega) hV.2⟩
    calc
      v = -|vE|^(2*n) := (SmallB151.negPow_coordV (by omega : 1 ≤ n) hv).symm
      _ ≤ x := neg_le_neg (pow_le_pow_left₀ (abs_nonneg V) hAbs _)
  have hJac := (RrChainC.renormalizedCoordinate_jacobianContinuous (a := c^2) E).mono
    (Icc_subset_Icc le_rfl hV0.1.le)
  have hCont : ContinuousOn w (Icc vE 0) :=
    fun V hV => (tildeV_hasDerivWithinAt (T := |t|) hV hJac).continuousWithinAt
  have hw₀ : w 0 = 0 := intervalIntegral.integral_same
  have hW : SurjOn w (Icc vE 0) (Icc (w vE) 0) := by
    intro W hW
    exact intermediate_value_Icc hvE₀ hCont (by simpa only [hw₀] using hW)
  refine ⟨?_,?_,?_⟩
  · rintro ⟨u,W⟩ hp
    rw [strip2_eq_prod] at hp
    obtain ⟨V,hV,hWV⟩ := hW hp.2
    obtain ⟨x,hx,hxV⟩ := hCoord hV
    obtain ⟨hFamily,hNull⟩ := hSlope u x hp.1 hx
    dsimp only [w,γ,t,c] at hWV
    rw [hxV,hWV] at hFamily hNull
    exact ⟨fun q => ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans (hFamily q).2.1,
      (le_add_of_nonneg_right (abs_nonneg _)).trans (hFamily q).2.2⟩,
      (le_add_of_nonneg_right (abs_nonneg _)).trans hNull⟩
  · intro p hp
    rw [strip2_eq_prod] at hp
    obtain ⟨x,hx,hxV⟩ := hCoord hp.2
    obtain ⟨hFamily,hNull⟩ := hSlope p.1 x hp.1 hx
    rw [hxV] at hFamily hNull
    exact ⟨fun q => ⟨(le_add_of_nonneg_left (abs_nonneg _)).trans (hFamily q).2.1,
      (le_add_of_nonneg_left (abs_nonneg _)).trans (hFamily q).2.2⟩,
      (le_add_of_nonneg_left (abs_nonneg _)).trans hNull⟩
  · intro u x hu hx
    exact ⟨fun q => (hSlope u x hu hx).1 q |>.2, (hSlope u x hu hx).2⟩

end CriticalCollapse.FrontierW84
