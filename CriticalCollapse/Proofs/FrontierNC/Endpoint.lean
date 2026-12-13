module

public import CriticalCollapse.Proofs.Prio14.PrescribedEndpoint
public import CriticalCollapse.Proofs.Prio14.ChartDensity
public import CriticalCollapse.Proofs.RiiOwnerC.Extension
public import CriticalCollapse.Proofs.RiiOwnerC.FrozenBridge
public import CriticalCollapse.Proofs.BdFam.LandedEndpointFamilies
public import CriticalCollapse.Proofs.Prio1.C0
public import CriticalCollapse.Proofs.RiiOwnerB.FirstScalarClosedSource
public import CriticalCollapse.Proofs.RiiOwnerB.FinalScalarClosedSource
public import CriticalCollapse.Proofs.RiiOwnerB.FinalScalarBoundaryLimit
public import CriticalCollapse.Proofs.RiiOwnerB.RadiusClosedSource
public import CriticalCollapse.Proofs.BdBondi.Identities

@[expose] public section
namespace CriticalCollapse.FrontierNC

open Set B0 B0x287 BnChainA Elem GammaCe Gcc258 Geom Gt36 LocRi191 NCData RrChainA RrChainC RrChainD Rrx294
open scoped ContDiff

/-- Graph node BD-AT0 (P65-BONDI-DIFFS §2.3 and BDFAM-CLOSE §2.3).
One coefficient, depending only on n and |Λ|, bounds the sum of the
two endpoint magnitudes for every one of the eight families. The
epsilon chart is the renormalized chart of the prescribed development. -/
theorem bdAt0 (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ)
    (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, e ≤ 1/16 ∧ ∃ C₈ > (0 : ℝ), ∀ uIn ∈ Ico (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1,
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
        ∀ u ∈ Icc uIn t, ∀ q : MiscBGB.KFamily,
          |q.value Dw Ωw rw φw (u,0)| + |q.value B Ωb rb φb (u,0)| ≤
            C₈ * |u|^(-q.weight) := by
  have hc := b0c_sq_eq n hn
  have hcBounds := Phia285.canonicalParameter_bounds hn hc
  let A := Phia285.sourceCurveDataConstant Λ hΛ (b0c n) hcBounds.1 hcBounds.2.1
  have hA : 0 < A := Phia285.sourceCurveDataConstant_pos Λ hΛ (b0c n) hcBounds.1 hcBounds.2.1
  obtain ⟨UI,hUI,hTrace⟩ :=
    Phia285.sourceCurveDataConstant_bounds Λ hΛ (b0c n) hcBounds.1 hcBounds.2.1
  obtain ⟨UG,hUG,_,hGap⟩ := B0ChainA.b0_source_cutoff n Λ hΛ
  obtain ⟨UB,hUB,CB,hCB,hBackground⟩ :=
    BdFam.Landed.backgroundEndpointFamilies_source n hn Λ hΛ A hA
  obtain ⟨UE,hUE,_,e,he,he16,CE,hCE,hEpsilon⟩ :=
    Prio14.s2At0E_on_prescribed_background n hn Λ hΛ
  let U := min UE (min UB (min UI UG))
  have hU : 0 < U := by dsimp [U]; positivity
  refine ⟨U,hU,e,he,he16,CE+CB,add_pos hCE hCB,?_⟩
  intro uIn huIn V0 hV0 Ωb rb φb hBG hExt eps heps heCut heIn c t v vE
  have hUe : U ≤ UE := min_le_left _ _
  have hUb : U ≤ UB := (min_le_right _ _).trans (min_le_left _ _)
  have hUi : U ≤ UI := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUg : U ≤ UG := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hAbs : |uIn| ≤ UG := by rw [abs_of_neg huIn.2]; linarith only [huIn.1,hUg]
  have hInE : uIn ∈ Ico (-UE) 0 := ⟨by linarith only [huIn.1,hUe],huIn.2⟩
  have hInB : uIn ∈ Ico (-UB) 0 := ⟨by linarith only [huIn.1,hUb],huIn.2⟩
  have hInI : uIn ∈ Ico (-UI) 0 := ⟨by linarith only [huIn.1,hUi],huIn.2⟩
  have hG := hGap uIn hAbs
  have hP1 := B0ChainA.glue_curve_gap hΛ huIn.2 hG
  obtain ⟨hRegI,_,_⟩ := B0ChainA.glue_physical_domains hΛ huIn.2 hG
  have hRI := B0in286.b0RegionI_eq_regionI hn Λ uIn
  have hSub : regionI c Λ uIn ⊆ b0D uIn := by
    rw [show c = b0c n from rfl,← hRI,← B0.regionI_union_regionII hΛ hP1]
    exact subset_union_left
  have hDiff : UniqueDiffOn ℝ (regionI c Λ uIn) := hRI ▸ hRegI.unique
  obtain ⟨hPaper,hCentre⟩ :=
    NonColl.nonCollapsingDataDefinition_smoothPaperBackground hn hΛ huIn.2 hV0.1 hBG
  have hTwo := hPaper 2 le_rfl
  have hCurve := hTrace uIn hInI _ _ _
    (Model2.isDoubleNullSolution_mono hTwo hSub hDiff)
    (RiiOwnerB.centerData_restrict hTwo hDiff hSub hCentre)
  let P := regionIIV n c Λ uIn
  let B := P ∪ coneC0Minus uIn
  have hR := RiiOwnerC.b0Region_eq_regionIIV hn hc Λ uIn
  have hC := RiiOwnerC.b0Cone_eq_coneC0Minus (uIn := uIn)
  have hDiffB : UniqueDiffOn ℝ B := by
    change UniqueDiffOn ℝ (P ∪ coneC0Minus uIn)
    rw [show P = _ from hR.symm,← hC]
    apply RiiOwnerC.reg41_uniqueDiffOn_union hn hΛ
    rw [hR]
    exact (RiiOwnerB.regionIIV_calculus hn hc hΛ).1
  have hSubB : B ⊆ b0P n uIn V0 := by
    intro p hp
    rcases hp with hp | hp
    · rw [show P = _ from hR.symm] at hp
      have hRD : B0.regionII n Λ uIn ⊆ b0D uIn := by
        rw [← B0.regionI_union_regionII hΛ hP1]
        exact subset_union_right
      have h := (toUV_image_b0D (show 1 ≤ n by omega) uIn).subset (image_mono hRD hp)
      exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.le.trans hV0.1.le⟩
    · exact ⟨hp.1,hp.2.1,hp.2.2 ▸ (b0Vchart_neg (n := n) hp.2.1).le,hp.2.2 ▸ hV0.1.le⟩
  have hSolB := Model2.isDoubleNullSolution_mono hBG.1 hSubB hDiffB
  have hChart : ∀ p ∈ P, toUV n (Eiib299.chartW n p) = p := by
    rintro p ⟨z,hz,rfl⟩
    change toUV n (Eiib299.chartW n (z.1,coordV n z.2)) = toUV n z
    rw [show Eiib299.chartW n (z.1,coordV n z.2) = z from
      Prod.ext rfl (SmallB151.negPow_coordV (by omega : 1 ≤ n) hz.2.2.2.le)]
  have hChartLapse : EqOn Ωb
      (fun p => (2 * (n : ℝ) * |p.2| ^ (2 * (n : ℝ) - 1)) *
        paperLapse n Ωb (Eiib299.chartW n p)) P := by
    intro p hp
    have hpneg := ((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp).2.2.2
    have hJ : 0 < 2 * (n : ℝ) * |p.2| ^ (2 * (n : ℝ) - 1) := by
      have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      exact mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr hpneg.ne) _)
    have hSecond := congrArg Prod.snd (hChart p hp)
    change b0Vchart n (Eiib299.chartW n p).2 = p.2 at hSecond
    simp only [paperLapse]
    rw [hChart p hp,hSecond]
    exact (mul_div_cancel₀ (Ωb p) hJ.ne').symm
  have hNegative (u : ℝ) (hu : u ∈ Icc uIn t) : u < 0 :=
    hu.2.trans_lt (uEps_neg heps)
  have hEndpoint (u : ℝ) (hu : u ∈ Icc uIn t) : (u,0) ∈ B :=
    Or.inr ⟨hu.1,hNegative u hu,rfl⟩
  have hBack := hBackground c hc uIn hInB _ _ _ hTwo hCentre hCurve
    B Ωb rb φb (Icc uIn t) subset_union_left
    (Prio14.regionIIV_cone_subset_closure (by omega) hΛ) hSolB hChartLapse
    (fun p hp => congrArg rb (hChart p hp).symm)
    (fun p hp => congrArg φb (hChart p hp).symm)
    (fun p hp => (hSubB hp).2.1.ne) hNegative hEndpoint
  obtain ⟨D,E,vStar,hStar,O,G,R,F,hO,hTraceData,hGData,d,
    hMax,hSeam,hFirst,hFirstSol,hStrip,hStripE,hMatch,hDD,hDO,hDR,hDP,hED,hEO,hER,hEP,hAt0⟩ :=
      hEpsilon uIn hInE V0 hV0 Ωb rb φb hBG hExt eps heps heCut heIn
  refine ⟨D,E,vStar,hStar,O,G,R,F,hO,hTraceData,hGData,d,
    hMax,hSeam,hFirst,hFirstSol,hStrip,hStripE,hMatch,hDD,hDO,hDR,hDP,hED,hEO,hER,hEP,?_⟩
  intro a0 T γ w wE fi Dw Ωw rw φw B' u hu q
  have hBg : |q.value B Ωb rb φb (u,0)| ≤ CB * |u|^(-q.weight) := by
    cases q with
    | gamma i => exact hBack u hu (.gamma i)
    | gammabar j => exact hBack u hu (.gammabar j)
    | scalar j => exact hBack u hu (.scalar j)
    | radialNull => exact hBack u hu .radialNull
  have hPerturbed := (hAt0 u hu).1 q
  simpa only [add_mul] using add_le_add hPerturbed hBg

end CriticalCollapse.FrontierNC
