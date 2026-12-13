module

public import CriticalCollapse.Proofs.Prio14.PrescribedC0
public import CriticalCollapse.Proofs.MiscBGB.EndpointConversion
public import CriticalCollapse.Proofs.MiscBGB.GeometryEnlarge
public import CriticalCollapse.Proofs.RrChainD.GSourceChart
public import CriticalCollapse.Proofs.Phia285.TraceExport
public import CriticalCollapse.Proofs.B0ChainA.InteriorSelected
public import CriticalCollapse.Proofs.B0ChainA.FrozenRegions
public import CriticalCollapse.Proofs.RiiOwnerB.DuPhiSource

@[expose] public section

namespace CriticalCollapse.Prio14

open Set B0 B0x287 BdBondi BdFam BnChainA DoubleNull Elem GammaCe Gcc258 Geom Gt36
  LocRi191 MiscBGB NCData RrChainA RrChainC RrChainD Rrx294
open scoped ContDiff

/-- S2-AT0-E (BDFAM-CLOSE §2.3) on the prescribed standing background.
All eight endpoint families and order-zero gamma-bar use the same
uniform coefficient, on the same closed strip and source solution
as S2-C0 and RR-65-4. The data-on-C coefficient is fixed at the input. -/
theorem s2At0E_on_prescribed_background_of_curve_data (n : ℕ) (hn : 4 ≤ n) (Λ A : ℝ)
    (hΛ : Λ < 0) (hA : 0 < A) :
    ∃ U > 0, U ≤ 1 ∧ ∃ e > 0, e ≤ 1/16 ∧ ∃ C > (0 : ℝ), ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1,
      ∀ (κ : ℝ) (Ωb rb φb : ℝ × ℝ → ℝ),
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
      HasCenterData (b0D uIn) (fun t => -b0c n*Real.log (-t))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
      HasCurveCData (b0c n) Λ uIn (regionI (b0c n) Λ uIn) A (paperLapse n Ωb)
        (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
      ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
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
        ∀ u ∈ Icc uIn t,
          (∀ q : MiscBGB.KFamily, |q.value Dw Ωw rw φw (u,0)| ≤ C*|u|^(-q.weight)) ∧
          |bondiGammabar Dw rw (u,0)| ≤ C := by
  obtain ⟨U,hU,hU1,e,he,he16,CG,hCG,run⟩ :=
    s2C0_on_prescribed_background_of_curve_data n hn Λ A hΛ hA
  let B := max 4 CG
  let M := B ^ 3
  let Ce := 1 + M + M ^ 2 + (M ^ 3 + M ^ 5) + M ^ 6 +
    (M ^ 11 + M ^ 5 + 2 * M ^ 4 * (M ^ 3 + M ^ 5)) +
    |Λ| * M ^ 2 + |Λ| * (M + M ^ 7)
  have hB4 : (4:ℝ) ≤ B := le_max_left _ _
  have hBG' : CG ≤ B := le_max_right _ _
  have hB1 : (1:ℝ) ≤ B := (by norm_num : (1:ℝ) ≤ 4).trans hB4
  have hB0 : 0 < B := one_pos.trans_le hB1
  have hCe : 0 < Ce := by dsimp [Ce, M]; positivity
  refine ⟨U,hU,hU1,e,he,he16,Ce+2,by linarith,?_⟩
  intro uIn hu V0 hV0 κ Ωb rb φb hBG hExt hCentre hData eps heps c t v vE
  obtain ⟨D,E,vStar,hvStar,O,G,R,P,hO,hTrace,hG,d,hMax,hSeam,hFirst,hFirstSol,
    hSecond,hSecondE,hFields,hDD,hDO,hDR,hDP,hED,hEO,hER,hEP,
    hC0,hOpenSol,hSol,hPhi,hLog,hR,hS1,hRows⟩ :=
    run uIn hu V0 hV0 κ Ωb rb φb hBG hExt hCentre hData eps heps
  let γ := fun z => E.OmegaSq (t,z) / partialV E.domain E.radius (t,z)
  let w := tildeV eps (c^2) |t| γ
  let fi := Function.invFunOn w (Icc vE 0)
  let Dw := strip2 uIn t (w vE)
  let Ω := fun p : ℝ × ℝ => E.OmegaEpsSq (p.1,fi p.2) * Real.exp (-coneLogJacobian E (c^2) (fi p.2))
  let r := fun p : ℝ × ℝ => E.radiusEps (p.1,fi p.2)
  let φ := fun p : ℝ × ℝ => E.phiEps (p.1,fi p.2)
  have hV : vE < 0 := (rrP_actualVSeamUnit D E heps.1).1
  have hwZero : w 0 = 0 := by simp [w,tildeV]
  have hChart := strip2G_actualChartC4 (a := c^2) E hV hV0.1.le
  have hfi0 : fi 0 = 0 := by
    have h := hChart.leftInvOn (right_mem_Icc.mpr hV.le)
    change fi (w 0) = 0 at h
    rwa [hwZero] at h
  have hw : w vE < 0 := by
    rw [← hwZero]
    exact hChart.strictMonoOn (left_mem_Icc.mpr hV.le) (right_mem_Icc.mpr hV.le) hV
  have htNeg : t < 0 := uEps_neg heps.1
  have huT : uIn < t :=
    ((bn01_between_iff hu.2 (by linarith only [hu.1,hU1]) heps.1).mpr
      (heps.2.trans_le (min_le_right _ _))).1
  have hDom : Icc uIn t ×ˢ Icc (w vE) 0 = Dw := by
    ext p
    simp only [Dw,strip2,mem_prod,mem_Icc,mem_ofPred_eq,and_assoc]
  have hdense : Dw ⊆ closure (interior Dw) := by
    rw [← hDom]
    simp only [interior_prod_eq,closure_prod_eq,closure_interior_Icc huT.ne,
      closure_interior_Icc hw.ne]
    exact Subset.rfl
  have hSol3 : IsDoubleNullSolution 3 Λ Dw Ω r φ := by
    obtain ⟨_,hDiff,_,_,_,hPos,hEq⟩ := hSol
    have hLapse : ContDiffOn ℝ 3 Ω Dw :=
      hLog.exp.congr (fun p hp => (Real.exp_log (hPos p hp)).symm)
    exact ⟨by decide,hDiff,hLapse,hR,hPhi,hPos,hEq⟩
  have ha : c^2 = 1-1/(2*(n:ℝ)) := b0Par_c_sq n hn
  have hc1 : (1:ℕ) ≤ n := by omega
  have hc2 : (2:ℕ) ≤ n := by omega
  have hc3 : (3:ℕ) ≤ n := by omega
  have normalized := rr65_enlarge (J := Unit) (n := n) (De := fun _ => Dw)
    (Omega2e := fun _ => Ω) (re := fun _ => r) (phie := fun _ => φ)
    (uIn := fun _ => uIn) (uEnd := fun _ => t) (Ve := fun _ => w vE)
    (inverseChart := fun _ => fi) hCG hBG' (fun _ => by
      rw [hDom]
      refine ⟨hPhi,hLog,hR,fun p hp => ?_⟩
      simpa only [← Real.rpow_natCast, Nat.cast_sub hc1, Nat.cast_sub hc2,
        Nat.cast_sub hc3, Nat.cast_one, Nat.cast_ofNat, ← ha, bondiGamma, c, Dw, r, Ω, φ, fi, w, γ, vE, t] using hRows p hp)
  have normalizedDw := normalized ()
  rw [hDom] at normalizedDw
  obtain ⟨C,hCEq,hC,hEndpoint⟩ := endpoint_of_geometry_and_scalar (n := n) (I := Icc uIn t)
    hn hB1 hfi0 hSol3 hdense Subset.rfl (fun _ hu' => hu'.2.trans_lt htNeg)
    (fun u hu' => show (u,0) ∈ Dw from ⟨hu'.1,hu'.2,hw.le,le_rfl⟩)
    (fun p hp => by
      obtain ⟨hrlo,hrhi,hru,hgb,hG1⟩ := hC0 p hp
      refine ⟨(mul_le_mul_of_nonneg_right ((inv_le_inv₀ hB0 (by norm_num)).2 hB4)
        (abs_nonneg _)).trans hrlo,hrhi.trans (mul_le_mul_of_nonneg_right hB4 (abs_nonneg _)),
        hru.trans hB1,hgb.trans (by linarith only [hB1]),(hS1 p hp).trans
          (mul_le_mul_of_nonneg_right hBG' (by positivity)),?_⟩
      exact (normalizedDw.2.2.2 p hp).2.2.2.2.2.2.1)
    normalizedDw
  change C = Ce at hCEq
  refine ⟨D,E,vStar,hvStar,O,G,R,P,hO,hTrace,hG,d,hMax,hSeam,hFirst,hFirstSol,
    hSecond,hSecondE,hFields,hDD,hDO,hDR,hDP,hED,hEO,hER,hEP,?_⟩
  change ∀ u ∈ Icc uIn t,
    (∀ q : MiscBGB.KFamily, |q.value Dw Ω r φ (u,0)| ≤ (Ce+2)*|u|^(-q.weight)) ∧
    |bondiGammabar Dw r (u,0)| ≤ Ce+2
  intro u hu'
  have hp : (u,0) ∈ Dw := ⟨hu'.1,hu'.2,hw.le,le_rfl⟩
  refine ⟨fun q => (hEndpoint u hu' q).trans (mul_le_mul_of_nonneg_right
    (by linarith only [hCEq] : C ≤ Ce+2) (by positivity)),
    (hC0 (u,0) hp).2.2.2.1.trans (by linarith only [hCe])⟩

/-- Graph node S2-AT0-E (BDFAM-CLOSE §2.3). For each standing
background the prescribed mixed development has the eight endpoint
bounds and order-zero gamma-bar estimate. The coefficient and both
cutoffs depend only on the integer index and cosmological constant.
The curve data use the explicit landed data-on-C coefficient. -/
theorem s2At0E_on_prescribed_background (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ)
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
        ∀ u ∈ Icc uIn t,
          (∀ q : MiscBGB.KFamily, |q.value Dw Ωw rw φw (u,0)| ≤ C*|u|^(-q.weight)) ∧
          |bondiGammabar Dw rw (u,0)| ≤ C := by
  have hc := Phia285.canonicalParameter_bounds hn (b0c_sq_eq n hn)
  let A := Phia285.sourceCurveDataConstant Λ hΛ (b0c n) hc.1 hc.2.1
  have hA : 0 < A := Phia285.sourceCurveDataConstant_pos Λ hΛ (b0c n) hc.1 hc.2.1
  obtain ⟨UI,hUI,sourceTrace⟩ :=
    Phia285.sourceCurveDataConstant_bounds Λ hΛ (b0c n) hc.1 hc.2.1
  obtain ⟨UG,hUG,_,sourceGap⟩ := B0ChainA.b0_source_cutoff n Λ hΛ
  obtain ⟨UE,hUE,hUE1,e,he,he16,C,hC,run⟩ :=
    s2At0E_on_prescribed_background_of_curve_data n hn Λ A hΛ hA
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
  exact run uIn huE V0 hV0 (kappaLN n (b0c n) Λ) Ωb rb φb hBG hExt hCentre hCurve eps
    ⟨heps,lt_min (heB.trans_lt (half_lt_self he)) he1⟩

end CriticalCollapse.Prio14
