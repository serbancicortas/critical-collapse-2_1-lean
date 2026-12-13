module

public import CriticalCollapse.Proofs.Prio10.UniformCanonicalDecomposition
public import CriticalCollapse.Proofs.RrChainC.ZeroOrderSourceGeometry
public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.BnChainA.ActualCommonCone
public import CriticalCollapse.Proofs.CovRootA.RestrictedGeometry
public import CriticalCollapse.Proofs.EpsChainA.BackgroundTraces
public import CriticalCollapse.Proofs.Prio10.BackgroundClosedRadial
public import CriticalCollapse.Proofs.Prio10.CoveredPhysicalDecomposition
public import CriticalCollapse.Proofs.Prio12.MixedConeRay
public import CriticalCollapse.Proofs.Prio12.MixedRegionICoverage
public import CriticalCollapse.Proofs.Prio12.MixedSourceDevelopment
public import CriticalCollapse.Proofs.Rm267.RootM
public import CriticalCollapse.Proofs.RrChainC.FirstStripPrescribedIncomingRows
public import CriticalCollapse.Proofs.RrChainC.FirstStripSourceIncomingRows
public import CriticalCollapse.Proofs.RrChainC.StripPrescribedConeFields
public import CriticalCollapse.Proofs.RrChainC.StripPrescribedSeam
public import CriticalCollapse.Proofs.RrChainC.StripSourceDispersion
public import CriticalCollapse.Proofs.RrChainD.OutgoingTraceUniqueness
public import CriticalCollapse.Proofs.RrChainD.SourceRegionICoverage

@[expose] public section

namespace CriticalCollapse.Prio10

open Set B0 B0x287 BdBondi BdFam BnChainA DoubleNull Elem Eps290 EpsChainA
  GammaCe Gcc258 Geom Gt36 LocRi191 NCData Prio12 RrChainA RrChainC RrChainD Rrx294
open scoped ContDiff

/-- Realize the prescribed exterior fields with their exact pullback domain. -/
private theorem bd_exteriorFields {n : ℕ} (hn : 1 ≤ n)
    {Λ eps uIn t v vStar V0 : ℝ} (hu : uIn < t) (htv : t < v)
    (hv : v ≤ vStar) (hStar : vStar < 0) (hV0 : 0 ≤ V0)
    {Ωb rb φb : ℝ × ℝ → ℝ}
    (hBg : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb)
    (a G R P : ℝ → ℝ)
    (hR : ∀ w ∈ Icc (b0VGamma n t) V0,
      R w = rb (t,w) ∧ P w = (1-eps)*φb (t,w))
    (hRv : ∀ w ∈ Icc (b0Vchart n v) V0,
      0 < derivWithin (fun x => rb (t,x)) (Icc (b0Vchart n v) V0) w) :
    let V := b0Vchart n v
    let H := bnc01CommonCoordinate n vStar
    let F := Function.invFunOn H (Icc (b0VGamma n t) V0)
    let X := H V0
    let XL := fun x => (R (F x), Real.log (derivWithin F (Icc t X) x * G (F x)), P (F x))
    ∀ (d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X) centerLine a
      (fun p => Real.exp (mixedDatum t a XL p).2.1)
      (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2)),
    ∃ E : ExteriorSolutionFields t eps Λ V V0,
      E.domain = b0P n uIn V0 ∧ E.OmegaSq = Ωb ∧ E.radius = rb ∧ E.phi = φb ∧
      E.domainEps = (Icc uIn t ×ˢ Icc V V0) ∩ (fun p : ℝ × ℝ => (p.1,H p.2)) ⁻¹' d.domain ∧
      (∀ p, E.radiusEps p = d.radius (p.1,H p.2) ∧
        E.phiEps p = d.scalar (p.1,H p.2) ∧
        E.OmegaEpsSq p = d.lapse (p.1,H p.2)*derivWithin H (Icc V V0) p.2) := by
  intro V H F X XL d
  have hv0 := hv.trans_lt hStar
  have ht0 := htv.trans hv0
  have hV : V < V0 := (b0Vchart_neg hv0).trans_le hV0
  have hHV : H V = v := bnc01_common_centre hn hStar hv
  have hSeam : t < H V := hHV ▸ htv
  have hSub : Icc V V0 ⊆ Icc (b0VGamma n t) V0 :=
    Icc_subset_Icc ((b0Vchart_le_iff hn ht0 hv0).2 htv.le) le_rfl
  let K := fun p : ℝ × ℝ => (p.1,H p.2)
  let D := (Icc uIn t ×ˢ Icc V V0) ∩ K ⁻¹' d.domain
  have hChart := (bnc01_common_compact_charts hn hStar hV).1
  obtain ⟨hSol,hCone⟩ := strip2B_mixedExteriorChart d hu hV hSeam le_rfl hChart
  have hStart : H (b0VGamma n t) = t :=
    bnc01_common_centre hn hStar (htv.le.trans hv)
  have hFull : IsIncrDiffeoOn 4 H F (Icc (b0VGamma n t) V0)
      (Icc (H (b0VGamma n t)) X) :=
    (bnc01_common_compact_charts (A := b0VGamma n t) hn hStar
      ((b0Vchart_neg ht0).trans_le hV0)).1
  rw [hStart] at hFull
  have hTrace (w : ℝ) (hw : w ∈ Icc V V0) :
      d.radius (t,H w) = R w ∧ d.scalar (t,H w) = P w := by
    have hw' := hSub hw
    have hh := hFull.mapsTo hw'
    have hd : (t,H w) ∈ dataM uIn t X := Or.inr ⟨rfl,hh.1,hh.2⟩
    have hInv := hFull.leftInvOn hw'
    have hr := d.data.2.1 hd
    have hp := d.data.2.2 hd
    change d.radius (t,H w) = (mixedDatum t a XL (t,H w)).1 at hr
    change d.scalar (t,H w) = (mixedDatum t a XL (t,H w)).2.2 at hp
    simpa only [mixedDatum,ite_true,XL,hInv] using And.intro hr hp
  have hbCone (w : ℝ) (hw : w ∈ Icc (b0VGamma n t) V0) : (t,w) ∈ b0P n uIn V0 :=
    ⟨hu.le,ht0,hw.1,hw.2⟩
  have hSlope (w : ℝ) (hw : w ∈ Icc V V0) : 0 < partialV (b0P n uIn V0) rb (t,w) := by
    have hDer := trace_hasDerivWithinAt (fun x hx => hbCone x (hSub hx))
      (hBg.2.2.2.1.differentiableOn (by norm_num) _ (hbCone w (hSub hw)))
    rw [← hDer.derivWithin (uniqueDiffOn_Icc hV w hw)]
    exact hRv w hw
  let E : ExteriorSolutionFields t eps Λ V V0 := {
    domain := b0P n uIn V0
    domainEps := D
    OmegaSq := Ωb
    OmegaEpsSq := fun p => d.lapse (K p)*derivWithin H (Icc V V0) p.2
    radius := rb
    radiusEps := d.radius ∘ K
    phi := φb
    phiEps := d.scalar ∘ K
    hVCV0 := hV
    solution := hBg
    solutionEps := hSol
    cone := fun w hw => hbCone w (hSub hw)
    coneEps := hCone
    radius_data := fun w hw => (hTrace w hw).1.trans (hR w (hSub hw)).1
    scalar_data := fun w hw => (hTrace w hw).2.trans (hR w (hSub hw)).2
    dRadius_pos := hSlope }
  exact ⟨E,rfl,rfl,rfl,rfl,rfl,fun _ => ⟨rfl,rfl,rfl⟩⟩

/-- Link the prescribed cone data while retaining the exact exterior fields. -/
private theorem bd_prescribedConeFields {n : ℕ} (hn : 4 ≤ n)
    {Λ eps uIn t v vStar V0 : ℝ} (hΛ : Λ ≤ 0) (hu : uIn < t) (htv : t < v)
    (hv : v < vStar) (hStar : vStar < 0) (hV0 : 0 < V0)
    {Ωb rb φb : ℝ × ℝ → ℝ} {aBg : ℝ → ℝ}
    (hBg : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb)
    (hCenter : HasCenterData (b0D uIn) aBg (paperLapse n Ωb)
      (fun p => rb (toUV n p)) (fun p => φb (toUV n p)))
    (a O G R P : ℝ → ℝ) (hO : O t = 1)
    (hG : ∀ w ∈ Ico (b0VGamma n t) 0,
      G w = 2*(n : ℝ)*|w|^((2*n-1 : ℕ) : ℝ)*O (inverseOutgoingChart n w))
    (hRP : ∀ w ∈ Icc (b0VGamma n t) V0, R w = rb (t,w) ∧ P w = (1-eps)*φb (t,w))
    (hRv : ∀ w ∈ Icc (b0Vchart n v) V0,
      0 < derivWithin (fun x => rb (t,x)) (Icc (b0Vchart n v) V0) w) :
    let V := b0Vchart n v
    let H := bnc01CommonCoordinate n vStar
    let F := Function.invFunOn H (Icc (b0VGamma n t) V0)
    let X := H V0
    let XL := fun x => (R (F x), Real.log (derivWithin F (Icc t X) x * G (F x)), P (F x))
    ∀ (d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X) centerLine a
      (fun p => Real.exp (mixedDatum t a XL p).2.1)
      (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2)),
    ∃ (I : NonCollapsingInteriorData t eps Λ) (E : NonCollapsingExteriorData I v V V0),
      I.domain = b0D uIn ∧ I.OmegaSq = paperLapse n Ωb ∧
      I.radius = (fun p => rb (toUV n p)) ∧ I.phi = (fun p => φb (toUV n p)) ∧
      E.domain = b0P n uIn V0 ∧ E.OmegaSq = Ωb ∧ E.radius = rb ∧ E.phi = φb ∧
      (∀ p ∈ d.domain, p.2 ≤ v → p ∈ I.domainEps ∧ I.OmegaEpsSq p = d.lapse p ∧
        I.radiusEps p = d.radius p ∧ I.phiEps p = d.scalar p) ∧
      E.domainEps = (Icc uIn t ×ˢ Icc V V0) ∩ (fun p : ℝ × ℝ => (p.1,H p.2)) ⁻¹' d.domain ∧
      (∀ w : ℝ × ℝ, w.2 ∈ Icc V 0 →
        E.OmegaEpsSq w = d.lapse (w.1,H w.2)*derivWithin H (Icc V 0) w.2 ∧
        E.radiusEps w = d.radius (w.1,H w.2) ∧ E.phiEps w = d.scalar (w.1,H w.2)) := by
  intro V H F X XL d
  have hn1 : 1 ≤ n := by omega
  have hv0 := hv.trans hStar
  have ht0 := htv.trans hv0
  have hV : V < 0 := b0Vchart_neg hv0
  have hPaper := (B0ChainB.paperChart_solutionAndPartialV hn (hu.trans ht0) hV0 hBg).1
  have hRInt (w : ℝ) (hw : w ∈ Ico t 0) :
      0 < partialV (b0D uIn) (fun p => rb (toUV n p)) (t,w) := by
    have hSeg (x : ℝ) (hx : x ∈ Icc t w) : (x,w) ∈ b0D uIn :=
      ⟨hu.le.trans hx.1,hx.2,hw.2⟩
    exact (show (0 : ℝ) < 1/2 by norm_num).trans_le
      (improveA3_partialV_lower (gtContU_solution_two hPaper) hΛ hw.1 hSeg
        (fun x hx => (hCenter.1 _ (hSeg x hx)).1)
        (hCenter.2 (w,w) (hSeg w ⟨hw.1,le_rfl⟩) rfl).1)
  have hRPInt (w : ℝ) (hw : w ∈ Ico t 0) :
      R (b0Vchart n w) = rb (toUV n (t,w)) ∧
        P (b0Vchart n w) = (1-eps)*φb (toUV n (t,w)) :=
    hRP _ ⟨(b0Vchart_le_iff hn1 ht0 hw.2).2 hw.1,(b0Vchart_neg hw.2).le.trans hV0.le⟩
  obtain ⟨I,hID,hIΩ,hIR,hIP,hInt,_⟩ :=
    strip2B_interiorFields hn hu htv hv hStar hV0.le hPaper hCenter hRInt a O G R P hO hG hRPInt d
  obtain ⟨E,hED,hEΩ,hER,hEP,hDomain,hExt⟩ :=
    bd_exteriorFields hn1 hu htv hv.le hStar hV0.le hBg a G R P hRP hRv d
  have hVv : H V = v := bnc01_common_centre hn1 hStar hv.le
  have hTop : v ≤ X := hVv ▸ (bnc01_common_smooth hn1 hStar).2.1.monotone (hV.le.trans hV0.le)
  have hp : (t,v) ∈ d.domain := d.contains (Or.inr ⟨rfl,htv.le,hTop⟩)
  have hIntSeam := (hInt (t,v) hp le_rfl).2.1
  have hExtSeam := (hExt (t,V)).2.2
  have hRad (w : ℝ) (_hw : w ∈ Icc V V0) (hw0 : w < 0) :
      E.radius (t,w) = I.radius (t,inverseOutgoingChart n w) := by
    rw [hER,hIR,inverseOutgoingChart_eq_b0vOfV]
    change rb (t,w) = rb (t,b0Vchart n (b0vOfV n w))
    rw [b0Vchart_b0vOfV hn1 hw0]
  have hBgSeam : E.OmegaSq (t,V) = outgoingJacobian n V * I.OmegaSq (t,v) := by
    rw [hEΩ,hIΩ,outgoingJacobian_sourceFormula n hV,
      Nat.cast_sub (by omega : 1 ≤ 2*n),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    change Ωb (t,V) = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1)) *
      (Ωb (t,V)/(2*(n : ℝ)*|V|^(2*(n : ℝ)-1)))
    have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hJ : (2*(n : ℝ)*|V|^(2*(n : ℝ)-1)) ≠ 0 :=
      (mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr hV.ne) _)).ne'
    simpa only [mul_div_assoc] using (mul_div_cancel_left₀ (Ωb (t,V)) hJ).symm
  obtain ⟨D,hD⟩ := strip2B_linkedCone hn1 htv hv hStar hV0.le I E hIntSeam hExtSeam hRad hBgSeam
  refine ⟨I,D,hID,hIΩ,hIR,hIP,?_,?_,?_,?_,hInt,?_,?_⟩
  · exact (congrArg ExteriorSolutionFields.domain hD).trans hED
  · exact (congrArg ExteriorSolutionFields.OmegaSq hD).trans hEΩ
  · exact (congrArg ExteriorSolutionFields.radius hD).trans hER
  · exact (congrArg ExteriorSolutionFields.phi hD).trans hEP
  · exact (congrArg ExteriorSolutionFields.domainEps hD).trans hDomain
  · intro w hw
    have hDer : derivWithin H (Icc V 0) w.2 = derivWithin H (Icc V V0) w.2 :=
      derivWithin_subset (Icc_subset_Icc le_rfl hV0.le) (uniqueDiffOn_Icc hV w.2 hw)
        (((bnc01_common_smooth hn1 hStar).1.differentiable (by simp)) w.2).differentiableWithinAt
    change D.toExteriorSolutionFields.OmegaEpsSq w = _ ∧
      D.toExteriorSolutionFields.radiusEps w = _ ∧ D.toExteriorSolutionFields.phiEps w = _
    rw [hD,hDer]
    exact ⟨(hExt w).2.2,(hExt w).1,(hExt w).2.1⟩

/-- STRIP2-B, STRIP2-CLOSE §§2.1–2.10. Uniform coverage, dispersion and
incoming bounds on one prescribed mixed development. -/
theorem bdDec_prescribed_strip_dispersion_uniform (n : ℕ) (hn : 4 ≤ n) (Λ η A : ℝ)
    (hΛ : Λ < 0) (hη : 0 < η) (hη1 : η ≤ 1/(4*(n : ℝ))) (hA : 0 < A) :
    ∃ U > 0, ∃ e > 0, ∃ CN > 0, ∃ C > 0, ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1,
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
        let T := uEps eps
        let v := epsilonSeam c Λ eps
        let V := epsilonVSeam n c Λ eps
        ∃ (I : NonCollapsingInteriorData T eps Λ)
          (E : NonCollapsingExteriorData I v V V0),
        ∃ vStar ∈ Ioo v 0, ∃ O G R P : ℝ → ℝ,
          O T = 1 ∧
          (∀ z ∈ Icc (b0VGamma n T) V0, R z = rb (T,z) ∧ P z = (1-eps)*φb (T,z)) ∧
          (∀ z ∈ Ico (b0VGamma n T) 0, G z =
            2*(n : ℝ)*|z|^((2*n-1 : ℕ) : ℝ)*O (inverseOutgoingChart n z)) ∧
          let H := bnc01CommonCoordinate n vStar
          let X := H V0
          let F := Function.invFunOn H (Icc (b0VGamma n T) V0)
          let XL := fun x => (R (F x),Real.log (derivWithin F (Icc T X) x*G (F x)),P (F x))
          let a := fun u => -((1-eps)*c)*Real.log (-u)
          ∃ d : BackwardDevelopment 3 Λ (kM uIn T X) (dataM uIn T X) centerLine a
            (fun p => Real.exp (mixedDatum T a XL p).2.1)
            (fun p => (mixedDatum T a XL p).1)
            (fun p => (mixedDatum T a XL p).2.2),
          let K := fun p : ℝ × ℝ => (p.1,H p.2)
          let Ophys := fun p : ℝ × ℝ => d.lapse (K p)*derivWithin H (Icc V 0) p.2
          let r := d.radius ∘ K
          let φ := d.scalar ∘ K
          I.domain = b0D uIn ∧ I.OmegaSq = paperLapse n Ωb ∧
          I.radius = (fun p => rb (toUV n p)) ∧ I.phi = (fun p => φb (toUV n p)) ∧
          E.domain = b0P n uIn V0 ∧ E.OmegaSq = Ωb ∧ E.radius = rb ∧ E.phi = φb ∧
          IsMaximalBackwardDevelopment d ∧
          firstStrip c Λ uIn eps ⊆ d.domain ∧
          IsDoubleNullSolution 3 Λ (firstStrip c Λ uIn eps) d.lapse d.radius d.scalar ∧
          strip2 uIn T V ⊆ K ⁻¹' d.domain ∧
          (∀ x ∈ Icc V 0, Ophys (T,x) = E.OmegaEpsSq (T,x) ∧
            r (T,x) = E.radiusEps (T,x) ∧ φ (T,x) = E.phiEps (T,x)) ∧
          IsDoubleNullSolution 3 Λ (strip2 uIn T V) Ophys r φ ∧
          let S := strip2 uIn T V
          let b := (cEps c eps)^2
          let m := (2*(n : ℝ)-1)*(1-eps)^2
          let gEnd := fun w => E.OmegaEpsSq (T,w)/partialV E.domainEps E.radiusEps (T,w)
          let rVEnd := fun w => partialV E.domain E.radius (T,w)
          let ψ := stripPsi T V φ
          S ⊆ E.domainEps ∧
          (∀ p ∈ S, E.OmegaEpsSq p = Ophys p ∧ E.radiusEps p = r p ∧ E.phiEps p = φ p) ∧
          (∀ u ∈ Icc uIn T,
            |partialU S E.phiEps (u,V)| ≤ CN*|u|^(-1 : ℝ) ∧
            |E.radiusEps (u,V)-|u|/2| ≤ CN*|u|^(c^2+2) ∧
            |partialU S E.radiusEps (u,V)+1/2| ≤ CN*|u|^2) ∧
          ∀ p ∈ S, let γ := Ophys p/partialV S r p
            0 < r p ∧ 0 < γ ∧ 0 < partialV S r p ∧
            ((∫ t in V..p.2, (partialV S ψ (p.1,t))^2) +
              (∫ s in p.1..T, ∫ t in V..p.2, |s|⁻¹*(partialV S ψ (s,t))^2) ≤
              C*|p.1|^(2+(4*(n : ℝ)-1)/(8*(n : ℝ)^2)-2*η)) ∧
            ((∫ s in p.1..T, |s|^(c^2)*(partialU S ψ (s,p.2))^2) ≤
              C*|p.1|^((5*(n : ℝ)-1)/(4*(n : ℝ)^2)-2*η)) ∧
            abs (|p.1|^b/γ-stripInvGammaWeight Λ b T gEnd p) ≤
              C*|p.1|^(2-alphaC c-η)*(|p.2|^m+|p.1|^(b+2)) ∧
            |partialV S r p-stripDvRA Λ b T gEnd rVEnd p| ≤
              C*|p.1|^(2-alphaC c-η)*(|p.2|^m+|p.1|^(b+2)) := by
  obtain ⟨U₁,hU₁,e₁,he₁,Cγ,hCγ,Cr,hCr,Cu,hCu,Cφ,hCφ,H₁⟩ := bdDec_sourceIncomingRowsUniform n hn Λ hΛ
  let B := 1+Cγ+Cr+Cu+Cφ
  have hB : 1 ≤ B := by dsimp [B]; linarith
  obtain ⟨U₂,hU₂,e,he,he16,C,hC,H₂⟩ := strip2B_sourceDispersion hn hΛ hη hη1 hA hB
  obtain ⟨_,_,K₀,hK₀,hCoeff⟩ := rrP_uniformCurveCoefficient hn hΛ
  let U := min U₁ (min U₂ (min 1 (1/(2*K₀))))
  have hU : 0 < U := lt_min hU₁ (lt_min hU₂ (lt_min one_pos (by positivity)))
  refine ⟨U,hU,min e₁ e,lt_min he₁ he,4*B+1,by positivity,C,hC,?_⟩
  intro uIn huIn V0 hV0
  have hu₁ : uIn ∈ Ioo (-U₁) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans_lt huIn.1,huIn.2⟩
  have hu₂ : uIn ∈ Ico (-U₂) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans huIn.1.le,huIn.2⟩
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; linarith only [huIn.1]
  have huOne : |uIn| ≤ 1 :=
    huAbs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have huK : |uIn| ≤ 1/(2*K₀) :=
    huAbs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have H₁' := H₁ uIn hu₁ V0 hV0
  intro κ Ωb rb φb hBg hBgPos hCenter hCurve eps hε c T v V
  let b := (cEps c eps)^2
  have hε₁ : eps ∈ Ioo (0:ℝ) (min e₁ (eps1 uIn)) :=
    ⟨hε.1,hε.2.trans_le (le_min ((min_le_left _ _).trans (min_le_left _ _)) (min_le_right _ _))⟩
  have hε₂ : eps ≤ e := hε.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε16 := hε₂.trans he16
  have hn1 : 1 ≤ n := by omega
  have hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) := b0c_sq_eq n hn
  have hcε : cEps c eps ≠ 0 := mul_ne_zero (by linarith) (b0Par_c_pos n hn).ne'
  obtain ⟨vStar,hvStar,O,R,P,G,hO,hRP,hG,τ,_,Ωc,rc,φc,hMix,d,hMax,
    _,_,_,_,hQ,hS₁,hRows,_⟩ := H₁' κ Ωb rb φb hBg hBgPos hCenter eps hε₁
  have hu : uIn < T := hMix.u_lt
  have hT := uEps_neg hε.1
  have hSmall : curveCoeffEps c Λ eps*|uIn|^(b+1) < 1 := by
    have hp : |uIn|^(b+1) ≤ |uIn| := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr huIn.2.ne) huOne
        (show (1 : ℝ) ≤ b + 1 from le_add_of_nonneg_left (sq_nonneg (cEps c eps)))
    calc
      _ ≤ K₀*|uIn| := mul_le_mul ((hCoeff c eps hc hε.1.le hε16).2) hp (by positivity) hK₀.le
      _ ≤ K₀*(1/(2*K₀)) := mul_le_mul_of_nonneg_left huK hK₀.le
      _ = 1/2 := by field_simp
      _ < 1 := by norm_num
  have htv : T < v := (r63b3_mixedData_le_regionIEps hu.le hT hΛ hcε hSmall).1
  have hv0 := hvStar.1.trans hvStar.2
  have hV : V < 0 := b0Vchart_neg hv0
  have hq (w : ℝ) (hw : w < 0) : b0Vchart n (inverseOutgoingChart n w) = w := by
    rw [inverseOutgoingChart_eq_b0vOfV,b0Vchart_b0vOfV hn1 hw]
  have hVInv : inverseOutgoingChart n V = v := bnc01_power_inverse hn1 hv0
  have hRv := (EpsChainA.nonCollapsingData_backgroundTraces_of_fullInputs hn hΛ huIn.2 hV0.1
    hBg hBgPos ⟨hu.le,hT⟩ hV (hVInv.symm ▸ htv)).2.2.2.2.2.1
  obtain ⟨I,E,hID,hIΩ,hIR,hIP,hED,hEΩ,hER,hEP,hInt,hDomain,hExt⟩ :=
    bd_prescribedConeFields hn hΛ.le hu htv hvStar.1 hvStar.2 hV0.1 hBg.1
      hCenter _ O G R P hO hG hRP hRv d
  obtain ⟨hSub,hIS,hIΩS,hIRS,hIPS,hKnown,hIn⟩ := strip2B_prescribedSeam hn1 hΛ hε.1
    hcε hu hSmall htv hvStar.1 hvStar.2 hV0.1.le d hQ hS₁ I hInt
  have hThese : ∀ p ∈ firstStrip c Λ uIn eps,
      |I.radiusEps p-|p.1|/2| ≤ B*|p.1|^(b+2) ∧
      |partialU (firstStrip c Λ uIn eps) I.radiusEps p+1/2| ≤ B*|p.1|^2 ∧
      abs (partialU (firstStrip c Λ uIn eps) I.phiEps p-cEps c eps/|p.1|) ≤
        B*|p.1|^(1-alphaEps c eps) ∧
      |(I.OmegaEpsSq p/partialV (firstStrip c Λ uIn eps) I.radiusEps p)/gammaA (cEps c eps) Λ p-1| ≤
        B*|p.1|^(2-alphaEps c eps) := by
    intro p hp
    rw [hIRS hp,partialU_congr hIRS hp,partialU_congr hIPS hp,hIΩS hp,partialV_congr hIRS hp]
    obtain ⟨hr,hru,hφ,hγ⟩ := hRows p hp
    have hCrB : Cr ≤ B := by dsimp [B]; linarith
    have hCuB : Cu ≤ B := by dsimp [B]; linarith
    have hCφB : Cφ ≤ B := by dsimp [B]; linarith
    have hCγB : Cγ ≤ B := by dsimp [B]; linarith
    exact ⟨hr.trans (mul_le_mul_of_nonneg_right hCrB (by positivity)),
      hru.trans (mul_le_mul_of_nonneg_right hCuB (by positivity)),
      hφ.trans (mul_le_mul_of_nonneg_right hCφB (by positivity)),
      hγ.trans (mul_le_mul_of_nonneg_right hCγB (by positivity))⟩
  have hW (w : ℝ) (hw : w < 0) :
      Eiib299.chartW n (T,w) = (T,inverseOutgoingChart n w) := by
    change (T,-|w|^(2*n)) = (T,-(-w)^(2*n))
    rw [abs_of_neg hw]
  have hr w (_ : w ∈ Icc V 0) (hw : w < 0) :
      E.radius (T,w) = I.radius (Eiib299.chartW n (T,w)) := by
    rw [hW w hw,hIR,hER]
    change rb (T,w) = rb (T,b0Vchart n (inverseOutgoingChart n w))
    rw [hq w hw]
  have hφ w (_ : w ∈ Icc V 0) (hw : w < 0) :
      E.phi (T,w) = I.phi (Eiib299.chartW n (T,w)) := by
    rw [hW w hw,hIP,hEP]
    change φb (T,w) = φb (T,b0Vchart n (inverseOutgoingChart n w))
    rw [hq w hw]
  have hΩ w (_ : w ∈ Icc V 0) (hw : w < 0) :
      E.OmegaSq (T,w) = (2*(n : ℝ)*|w|^(2*(n : ℝ)-1))*I.OmegaSq (Eiib299.chartW n (T,w)) := by
    rw [hW w hw,hIΩ,hEΩ]
    change Ωb (T,w) = (2*(n : ℝ)*|w|^(2*(n : ℝ)-1)) *
      (Ωb (T,b0Vchart n (inverseOutgoingChart n w))/
        (2*(n : ℝ)*|b0Vchart n (inverseOutgoingChart n w)|^(2*(n : ℝ)-1)))
    rw [hq w hw]
    have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hJ : (2*(n : ℝ)*|w|^(2*(n : ℝ)-1)) ≠ 0 :=
      (mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr hw.ne) _)).ne'
    simpa only [mul_div_assoc] using (mul_div_cancel_left₀ (Ωb (T,w)) hJ).symm
  have hBgSol : IsDoubleNullSolution 2 Λ (b0D uIn) I.OmegaSq I.radius I.phi := by
    rw [← hID]
    exact gtContU_solution_two I.solution
  have hBgCentre : HasCenterData (b0D uIn) (phiCenterLog c) I.OmegaSq I.radius I.phi := by
    rw [hIΩ,hIR,hIP]
    exact hCenter
  have hBgCurve : HasCurveCData c Λ uIn (regionI c Λ uIn) A I.OmegaSq I.radius I.phi := by
    rw [hIΩ,hIR,hIP]
    exact hCurve
  let H := bnc01CommonCoordinate n vStar
  let K := fun p : ℝ × ℝ => (p.1,H p.2)
  let Ω := fun p => d.lapse (K p)*derivWithin H (Icc V 0) p.2
  let r := d.radius ∘ K
  let φ := d.scalar ∘ K
  have hSeam : T < H V := (show H V = v from bnc01_common_centre hn1 hvStar.2 hvStar.1.le).symm ▸ htv
  have hTop : H 0 ≤ H V0 := (bnc01_common_smooth hn1 hvStar.2).2.1.monotone hV0.1.le
  have hChart := (bnc01_common_compact_charts hn1 hvStar.2 hV).1
  have hOutgoing w (hw : w ∈ Icc V 0) : Ω (T,w) = E.OmegaEpsSq (T,w) ∧
      r (T,w) = E.radiusEps (T,w) ∧ φ (T,w) = E.phiEps (T,w) :=
    ⟨(hExt (T,w) hw).1.symm,(hExt (T,w) hw).2.1.symm,(hExt (T,w) hw).2.2.symm⟩
  have hFinal := H₂ hc hε.1 hε₂ hu₂ hu.le hV0.1.le I E hBgSol hBgCentre hBgCurve hr hΩ hφ
    hSub hIS hThese hMix d hMax hSeam hTop hChart hKnown hOutgoing hIn
  let S := strip2 uIn T V
  have hES : S ⊆ E.domainEps := by
    rw [hDomain]
    intro p hp
    exact ⟨⟨⟨hp.1,hp.2.1⟩,hp.2.2.1,hp.2.2.2.trans hV0.1.le⟩,hFinal.1 hp⟩
  have hEq (p : ℝ × ℝ) (hp : p ∈ S) :
      E.OmegaEpsSq p = Ω p ∧ E.radiusEps p = r p ∧ E.phiEps p = φ p :=
    hExt p hp.2.2
  have hH := hIn
  have hSame : S ∩ K ⁻¹' d.domain = S := inter_eq_left.mpr hFinal.1
  change ∀ u ∈ Icc uIn T, _ ∧ partialU (S ∩ K ⁻¹' d.domain) r (u,V) = _ ∧
    _ at hH
  rw [hSame] at hH
  have hFirst : firstStrip c Λ uIn eps ⊆ d.domain :=
    ((Prio12.rr64b1_firstStripInMixed hΛ hε.1 hcε hu.le hSmall le_rfl).1).trans hQ
  refine ⟨I,E,vStar,hvStar,O,G,R,P,hO,hRP,hG,d,hID,hIΩ,hIR,hIP,hED,hEΩ,hER,hEP,
    hMax,hFirst,hS₁,hFinal.1,hOutgoing,hFinal.2.1,hES,hEq,?_,hFinal.2.2⟩
  intro u hu'
  have hp : (u,V) ∈ S := ⟨hu'.1,hu'.2,le_rfl,hV.le⟩
  have hf : (u,v) ∈ firstStrip c Λ uIn eps :=
    strip2Z0_incomingInFirstStrip hΛ hcε hε.1 hu'
  obtain ⟨hRad,hRu,hPu,_⟩ := hThese (u,v) hf
  obtain ⟨hrEq,huEq,hpEq,_⟩ := hH u hu'
  change r (u,V) = I.radiusEps (u,v) at hrEq
  change partialU S φ (u,V) = partialU (firstStrip c Λ uIn eps) I.phiEps (u,v) at hpEq
  change |partialU S E.phiEps (u,V)| ≤ _ ∧ |E.radiusEps (u,V)-|u|/2| ≤ _ ∧
    |partialU S E.radiusEps (u,V)+1/2| ≤ _
  rw [partialU_congr (fun p hp => (hEq p hp).2.2) hp,hpEq,
    (hEq _ hp).2.1,hrEq,partialU_congr (fun p hp => (hEq p hp).2.1) hp,huEq]
  have hUn : u < 0 := hu'.2.trans_lt hT
  have hU0 := abs_pos.mpr hUn.ne
  have hUle : |u| ≤ 1 := by
    rw [abs_of_neg hUn]
    rw [abs_of_neg huIn.2] at huOne
    linarith only [hu'.1,huOne]
  have hTU : |T| ≤ |u| := by rw [abs_of_neg hT,abs_of_neg hUn]; linarith only [hu'.2]
  have hRh := (strip2Z0_sourcePower hn hc hε.1 hε16 hTU hUle 2).2
  have hB0 : 0 ≤ B := by dsimp only [B]; linarith
  refine ⟨?_,?_,hRu.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩
  · have hβ : 0 ≤ 2-alphaEps c eps := by
      obtain ⟨h₀,h₁⟩ := rrP_sourceParameterBounds hn hc
      have hb' := rrP_parameterShifts h₀ h₁ hε.1.le hε16
      have hb1 : (cEps c eps)^2 ≤ 1 := hb'.2.2.2.2.1.trans h₁.le
      unfold alphaEps
      nlinarith only [hb1,sq_nonneg (cEps c eps),
        mul_nonneg (sub_nonneg.mpr hb1) (sq_nonneg (cEps c eps))]
    have hpow : |u|^(1-alphaEps c eps) ≤ |u|^(-1:ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hU0 hUle (by linarith only [hβ])
    have hce1 : |cEps c eps| ≤ 1 := by
      have hs : (cEps c eps)^2 ≤ 1 := (rrP_parameterShifts (rrP_sourceParameterBounds hn hc).1
        (rrP_sourceParameterBounds hn hc).2 hε.1.le hε16).2.2.2.2.1.trans
        (rrP_sourceParameterBounds hn hc).2.le
      exact abs_le_of_sq_le_sq (by simpa only [one_pow] using hs) zero_le_one
    have hCauchy : abs (cEps c eps / |u|) ≤ |u|^(-1:ℝ) := by
      rw [abs_div,abs_abs,Real.rpow_neg_one,div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hU0.le) hce1
    calc
      _ ≤ abs (partialU (firstStrip c Λ uIn eps) I.phiEps (u,v)-cEps c eps/|u|) +
          abs (cEps c eps/|u|) := by
        convert abs_add_le (partialU (firstStrip c Λ uIn eps) I.phiEps (u,v)-cEps c eps/|u|)
          (cEps c eps/|u|) using 2
        ring
      _ ≤ B*|u|^(-1:ℝ)+|u|^(-1:ℝ) :=
        add_le_add (hPu.trans (mul_le_mul_of_nonneg_left hpow hB0)) hCauchy
      _ ≤ (4*B+1)*|u|^(-1:ℝ) := by nlinarith only [mul_nonneg hB0 (Real.rpow_nonneg hU0.le (-1))]
  · exact (hRad.trans (mul_le_mul_of_nonneg_left hRh hB0)).trans
      (by nlinarith only [Real.rpow_nonneg hU0.le (c^2+2)])

end CriticalCollapse.Prio10
