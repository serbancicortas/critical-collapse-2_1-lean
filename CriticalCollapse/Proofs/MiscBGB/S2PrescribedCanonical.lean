module

public import CriticalCollapse.Proofs.MiscBGB.S2PrescribedC0
public import CriticalCollapse.Proofs.MiscBGB.S2PrescribedSlope
public import CriticalCollapse.Proofs.Prio14.PrescribedEndpoint

@[expose] public section
namespace CriticalCollapse.MiscBGB

open Set B0 B0x287 BdBondi BdFam BnChainA DoubleNull Elem GammaCe Gcc258 Geom Gt36
  LocRi191 NCData RrChainA RrChainC RrChainD Rrx294
open scoped ContDiff

/-- Graph node S2-C0 (BDFAM-CLOSE §2). The radius, lapse, and scalar controls on the closed strip
use the curve data derived from the prescribed background, with constants
chosen from the integer index and cosmological constant. -/
theorem s2C0_on_canonical_background (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ)
    (hΛ : Λ < 0) :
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
  have hc := Phia285.canonicalParameter_bounds hn (b0c_sq_eq n hn)
  let A := Phia285.sourceCurveDataConstant Λ hΛ (b0c n) hc.1 hc.2.1
  have hA : 0 < A := Phia285.sourceCurveDataConstant_pos Λ hΛ (b0c n) hc.1 hc.2.1
  obtain ⟨UI,hUI,sourceTrace⟩ :=
    Phia285.sourceCurveDataConstant_bounds Λ hΛ (b0c n) hc.1 hc.2.1
  obtain ⟨UG,hUG,_,sourceGap⟩ := B0ChainA.b0_source_cutoff n Λ hΛ
  obtain ⟨UE,hUE,hUE1,e,he,he16,CG,hCG,run⟩ :=
    s2C0_on_prescribed_background n hn Λ A (kappaLN n (b0c n) Λ) hΛ hA
  let U := min UE (min UI UG)
  have hU : 0 < U := lt_min hUE (lt_min hUI hUG)
  refine ⟨U/2,half_pos hU,(half_lt_self hU).le.trans ((min_le_left _ _).trans hUE1),
    e/2,half_pos he,(half_lt_self he).le.trans he16,CG,hCG,?_⟩
  intro uIn hu' V0 hV0 Ωb rb φb hBG hExt eps heps heB he1
  have hu : uIn ∈ Ioo (-U) 0 := ⟨(neg_lt_neg (half_lt_self hU)).trans_le hu'.1,hu'.2⟩
  have hAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; exact (neg_le.mp hu.1.le)
  have huE : uIn ∈ Ioo (-UE) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans_lt hu.1,hu.2⟩
  have huI : uIn ∈ Ico (-UI) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans hu.1.le,hu.2⟩
  have hGap := sourceGap uIn (hAbs.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hRegI,_,_⟩ := B0ChainA.glue_physical_domains hΛ hu.2 hGap
  have hRI := B0in286.b0RegionI_eq_regionI hn Λ uIn
  have hSub : regionI (b0c n) Λ uIn ⊆ b0D uIn := by
    rw [← hRI,← B0.regionI_union_regionII hΛ (B0ChainA.glue_curve_gap hΛ hu.2 hGap)]
    exact subset_union_left
  have hDiff : UniqueDiffOn ℝ (regionI (b0c n) Λ uIn) := hRI ▸ hRegI.unique
  obtain ⟨hPaper,hCentre⟩ :=
    NonColl.nonCollapsingDataDefinition_smoothPaperBackground hn hΛ hu.2 hV0.1 hBG
  have hTwo := hPaper 2 le_rfl
  have hCurve := sourceTrace uIn huI _ _ _
    (Model2.isDoubleNullSolution_mono hTwo hSub hDiff)
    (RiiOwnerB.centerData_restrict hTwo hDiff hSub hCentre)
  exact run uIn ⟨huE.1.le, huE.2⟩ V0 hV0 Ωb rb φb hBG hExt hCurve eps
    heps (heB.trans (half_lt_self he).le) he1

/-- Graph node S2-SLOPE-E (BDFAM-CLOSE §2). The epsilon-side family slopes and radial-null bound on the closed strip
use the curve data derived from the prescribed background, with constants
chosen from the integer index and cosmological constant. -/
theorem s2SlopeE_on_canonical_background (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ)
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
            |partialV Dw (q.value Dw Ωw rw φw) p| ≤ C * |p.1| ^ (-12 : ℝ) ∧
            |partialV Dw (q.value Dw Ωw rw φw) p| ≤ C * |p.1| ^ (-20 : ℝ) ∧
            |partialV Dw (q.value Dw Ωw rw φw) p| ≤ C * |p.1| ^ (-100 : ℝ)) ∧
          |partialV Dw (KFamily.value .radialNull Dw Ωw rw φw) p| ≤
            C * |p.1| ^ (-8 : ℝ) := by
  have hc := Phia285.canonicalParameter_bounds hn (b0c_sq_eq n hn)
  let A := Phia285.sourceCurveDataConstant Λ hΛ (b0c n) hc.1 hc.2.1
  have hA : 0 < A := Phia285.sourceCurveDataConstant_pos Λ hΛ (b0c n) hc.1 hc.2.1
  obtain ⟨UI,hUI,sourceTrace⟩ :=
    Phia285.sourceCurveDataConstant_bounds Λ hΛ (b0c n) hc.1 hc.2.1
  obtain ⟨UG,hUG,_,sourceGap⟩ := B0ChainA.b0_source_cutoff n Λ hΛ
  obtain ⟨UE,hUE,hUE1,e,he,he16,C,hC,run⟩ :=
    s2SlopeE_on_prescribed_background_of_curve_data n hn Λ A (kappaLN n (b0c n) Λ) hΛ hA
  let U := min UE (min UI UG)
  have hU : 0 < U := lt_min hUE (lt_min hUI hUG)
  refine ⟨U/2,half_pos hU,(half_lt_self hU).le.trans ((min_le_left _ _).trans hUE1),
    e/2,half_pos he,(half_lt_self he).le.trans he16,C,hC,?_⟩
  intro uIn hu' V0 hV0 Ωb rb φb hBG hExt eps heps heB he1
  have hu : uIn ∈ Ioo (-U) 0 := ⟨(neg_lt_neg (half_lt_self hU)).trans_le hu'.1,hu'.2⟩
  have hAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; exact (neg_le.mp hu.1.le)
  have huE : uIn ∈ Ioo (-UE) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans_lt hu.1,hu.2⟩
  have huI : uIn ∈ Ico (-UI) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans hu.1.le,hu.2⟩
  have hGap := sourceGap uIn (hAbs.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hRegI,_,_⟩ := B0ChainA.glue_physical_domains hΛ hu.2 hGap
  have hRI := B0in286.b0RegionI_eq_regionI hn Λ uIn
  have hSub : regionI (b0c n) Λ uIn ⊆ b0D uIn := by
    rw [← hRI,← B0.regionI_union_regionII hΛ (B0ChainA.glue_curve_gap hΛ hu.2 hGap)]
    exact subset_union_left
  have hDiff : UniqueDiffOn ℝ (regionI (b0c n) Λ uIn) := hRI ▸ hRegI.unique
  obtain ⟨hPaper,hCentre⟩ :=
    NonColl.nonCollapsingDataDefinition_smoothPaperBackground hn hΛ hu.2 hV0.1 hBG
  have hTwo := hPaper 2 le_rfl
  have hCurve := sourceTrace uIn huI _ _ _
    (Model2.isDoubleNullSolution_mono hTwo hSub hDiff)
    (RiiOwnerB.centerData_restrict hTwo hDiff hSub hCentre)
  exact run uIn ⟨huE.1.le, huE.2⟩ V0 hV0 Ωb rb φb hBG hExt hCurve eps
    heps (heB.trans (half_lt_self he).le) he1

end CriticalCollapse.MiscBGB
