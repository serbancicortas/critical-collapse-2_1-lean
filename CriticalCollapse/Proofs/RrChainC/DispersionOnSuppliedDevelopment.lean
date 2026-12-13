module

public import CriticalCollapse.Proofs.RrChainC.StripPrescribedDispersion
public import CriticalCollapse.Proofs.RrChainC.DispersionSuppliedTrace
public import CriticalCollapse.Proofs.RrChainC.StripSuppliedBoundaryValues
public import CriticalCollapse.Proofs.RrChainC.StripSuppliedPositivity
public import CriticalCollapse.Proofs.RrChainC.StripCommonExteriorTrace

@[expose] public section
namespace CriticalCollapse.RrChainC

open Set B0 BnChainA Elem NCData GammaCe Rrx294 RrChainA Geom Gcc258 LocRi191 DoubleNull

/-- STRIP2-B (STRIP2-CLOSE §§2.1–2.10) on supplied source fields.
The actual prescribed mixed development covers the strip. Every
strip solution with both of its characteristic traces obeys the same four corrected dispersion estimates.
The cone carriers and maximal development are standing inputs. -/
theorem strip2B_onSuppliedDevelopment {n : ℕ} (hn : 4 ≤ n) {Λ η A A₁ : ℝ}
    (hΛ : Λ < 0) (hη : 0 < η) (hη1 : η ≤ 1/(4*(n : ℝ))) (hA : 0 < A) (hA₁ : 1 ≤ A₁) :
    ∃ U > 0, ∃ e > 0, e ≤ 1/16 ∧ ∃ C > 0,
      ∀ {c eps uIn V0 : ℝ}, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      0 < eps → eps ≤ e → uIn ∈ Ico (-U) 0 → uIn ≤ uEps eps → 0 ≤ V0 →
      ∀ (I : NonCollapsingInteriorData (uEps eps) eps Λ)
        (E : NonCollapsingExteriorData I (epsilonSeam c Λ eps) (epsilonVSeam n c Λ eps) V0),
      let T := uEps eps
      let v := epsilonSeam c Λ eps
      let V := epsilonVSeam n c Λ eps
      let b := (cEps c eps)^2
      let m := (2*(n : ℝ)-1)*(1-eps)^2
      let F₁ := firstStrip c Λ uIn eps
      let D₀ := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D₀ I.OmegaSq I.radius I.phi →
      HasCenterData D₀ (phiCenterLog c) I.OmegaSq I.radius I.phi →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A I.OmegaSq I.radius I.phi →
      (∀ w ∈ Icc V 0, w < 0 → E.radius (T,w) = I.radius (Eiib299.chartW n (T,w))) →
      (∀ w ∈ Icc V 0, w < 0 → E.OmegaSq (T,w) =
        (2*(n : ℝ)*|w|^(2*(n : ℝ)-1))*I.OmegaSq (Eiib299.chartW n (T,w))) →
      (∀ w ∈ Icc V 0, w < 0 → E.phi (T,w) = I.phi (Eiib299.chartW n (T,w))) →
      F₁ ⊆ I.domainEps →
      IsDoubleNullSolution 3 Λ F₁ I.OmegaEpsSq I.radiusEps I.phiEps →
      (∀ p ∈ F₁,
        |I.radiusEps p-|p.1|/2| ≤ A₁*|p.1|^(b+2) ∧
        |partialU F₁ I.radiusEps p+1/2| ≤ A₁*|p.1|^2 ∧
        abs (partialU F₁ I.phiEps p-cEps c eps/|p.1|) ≤ A₁*|p.1|^(1-alphaEps c eps) ∧
        |(I.OmegaEpsSq p/partialV F₁ I.radiusEps p)/gammaA (cEps c eps) Λ p-1| ≤
          A₁*|p.1|^(2-alphaEps c eps)) →
      HasCenterData (kM uIn T v) (fun s => -((1-eps)*b0c n)*Real.log (-s))
        I.OmegaEpsSq I.radiusEps I.phiEps →
      IsDoubleNullSolution 3 Λ (kM uIn T v) I.OmegaEpsSq I.radiusEps I.phiEps →
      ∀ vStar, v < vStar → vStar < 0 →
      ∃ Rp Pp Gp : ℝ → ℝ,
      (∀ w ∈ Ico (b0VGamma n T) 0,
        Rp w = I.radiusEps (T,inverseOutgoingChart n w) ∧
        Pp w = I.phiEps (T,inverseOutgoingChart n w) ∧
        Gp w = outgoingJacobian n w*I.OmegaEpsSq (T,inverseOutgoingChart n w)) ∧
      (∀ w ∈ Icc V V0,
        Rp w = E.radiusEps (T,w) ∧ Pp w = E.phiEps (T,w) ∧ Gp w = E.OmegaEpsSq (T,w)) ∧
      let H := bnc01CommonCoordinate n vStar
      let F := Function.invFunOn H (Icc (b0VGamma n T) V0)
      let X := H V0
      let XL := fun x => (Rp (F x), Real.log (derivWithin F (Icc T X) x*Gp (F x)), Pp (F x))
      let aC := fun s => -((1-eps)*b0c n)*Real.log (-s)
      ∀ {τ : ℝ} {Ωc rc φc : ℝ × ℝ → ℝ},
      MixedData 3 Λ uIn T X τ aC XL Ωc rc φc →
      ∀ (d : BackwardDevelopment 3 Λ (kM uIn T X) (dataM uIn T X) centerLine aC
        (fun p => Real.exp (mixedDatum T aC XL p).2.1)
        (fun p => (mixedDatum T aC XL p).1) (fun p => (mixedDatum T aC XL p).2.2)),
      IsMaximalBackwardDevelopment d →
      let K := fun p : ℝ × ℝ => (p.1,H p.2)
      let R := strip2 uIn T V
      let Ω := fun p => d.lapse (K p)*derivWithin H (Icc V 0) p.2
      let r := d.radius ∘ K
      let φ := d.scalar ∘ K
      let gEnd := fun w => E.OmegaEpsSq (T,w)/partialV E.domainEps E.radiusEps (T,w)
      let rVEnd := fun w => partialV E.domain E.radius (T,w)
      R ⊆ K ⁻¹' d.domain ∧ IsDoubleNullSolution 3 Λ R Ω r φ ∧
      ∀ (O R' P : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 3 Λ R O R' P →
      (∀ w ∈ Icc V 0, O (T,w) = E.OmegaEpsSq (T,w) ∧
        R' (T,w) = E.radiusEps (T,w) ∧ P (T,w) = E.phiEps (T,w)) →
      (∀ u ∈ Icc uIn T, O (u,V) = outgoingJacobian n V * I.OmegaEpsSq (u,v) ∧
        R' (u,V) = I.radiusEps (u,v) ∧ P (u,V) = I.phiEps (u,v)) →
      let ψ' := stripPsi T V P
      ∀ p ∈ R, let γ := O p/partialV R R' p
        0 < R' p ∧ 0 < γ ∧ 0 < partialV R R' p ∧
        ((∫ t in V..p.2, (partialV R ψ' (p.1,t))^2) +
          (∫ s in p.1..T, ∫ t in V..p.2, |s|⁻¹*(partialV R ψ' (s,t))^2) ≤
          C*|p.1|^(2+(4*(n : ℝ)-1)/(8*(n : ℝ)^2)-2*η)) ∧
        ((∫ s in p.1..T, |s|^(c^2)*(partialU R ψ' (s,p.2))^2) ≤
          C*|p.1|^((5*(n : ℝ)-1)/(4*(n : ℝ)^2)-2*η)) ∧
        abs (|p.1|^b/γ-stripInvGammaWeight Λ b T gEnd p) ≤
          C*|p.1|^(2-alphaC c-η)*(|p.2|^m+|p.1|^(b+2)) ∧
        |partialV R R' p-stripDvRA Λ b T gEnd rVEnd p| ≤
          C*|p.1|^(2-alphaC c-η)*(|p.2|^m+|p.1|^(b+2)) := by
  obtain ⟨U,hU,e,he,he16,C,hC,H⟩ := strip2B_dispersionOnPrescribedMixed hn hΛ hη hη1 hA hA₁
  obtain ⟨_,_,Kmax,hKmax,hCoeff⟩ := rrP_uniformCurveCoefficient hn hΛ
  let U' := min U (min 1 (1/(2*Kmax)))
  refine ⟨U',lt_min hU (lt_min one_pos (by positivity)),e,he,he16,C,hC,?_⟩
  intro c eps uIn V0 hc hep heE huIn hu hV0 I E T v V b m F₁ D₀
    hSol hCenter hCurve hr hΩ hφ hCov hF₁ hRows hCentreQ hQ vStar hv hStar
  have hUIn : uIn ∈ Ico (-U) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans huIn.1,huIn.2⟩
  have hPar := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hPar.1 hPar.2 hep.le (heE.trans he16)
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hShift.2.2.2.1])
  have hAbs : |uIn| ≤ U' := by rw [abs_of_neg huIn.2]; linarith only [huIn.1]
  have hAbs1 : |uIn| ≤ 1 := hAbs.trans ((min_le_right U _).trans (min_le_left _ _))
  have hAbsK : |uIn| ≤ 1/(2*Kmax) :=
    hAbs.trans ((min_le_right U _).trans (min_le_right _ _))
  have hSmall : curveCoeffEps c Λ eps*|uIn|^((cEps c eps)^2+1) < 1 := by
    have hPow : |uIn|^((cEps c eps)^2+1) ≤ |uIn| := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr huIn.2.ne)
        hAbs1 (show (1:ℝ) ≤ (cEps c eps)^2+1 from le_add_of_nonneg_left (sq_nonneg (cEps c eps)))
    calc
      _ ≤ Kmax*|uIn| := mul_le_mul (hCoeff c eps hc hep.le (heE.trans he16)).2
        hPow (by positivity) hKmax.le
      _ ≤ Kmax*(1/(2*Kmax)) := mul_le_mul_of_nonneg_left hAbsK hKmax.le
      _ = 1/2 := by field_simp
      _ < 1 := by norm_num
  have htv : T < v := (r63b3_mixedData_le_regionIEps hu (uEps_neg hep) hΛ hce hSmall).1
  obtain ⟨Rp,Pp,Gp,hInt,hExt,run⟩ :=
    H hc hep heE hUIn hu hV0 I E hSol hCenter hCurve hr hΩ hφ
      hCov hF₁ hRows hCentreQ hQ vStar hv hStar
  refine ⟨Rp,Pp,Gp,hInt,hExt,?_⟩
  intro Hc F X XL aC τ Ωc rc φc hData d hMax K R Ω r φ gEnd rVEnd
  obtain ⟨hCover,hRefSol,hEstimate⟩ := run hData d hMax
  have hu' : uIn < T := hData.u_lt
  have hV : V < 0 := (rrP_actualVSeamUnit I E hep).1
  have hn1 : 1 ≤ n := by omega
  have hGp w (hw : w ∈ Icc V V0) : 0 < Gp w := by
    rw [(hExt w hw).2.2]
    exact E.solutionEps.2.2.2.2.2.1 _ (E.coneEps w hw)
  have hOut₀ := strip2B_commonExteriorTrace hn1 htv hv.le hStar hV0 aC Gp Rp Pp hGp d
  have hChart := (bnc01_common_compact_charts hn1 hStar (hV.trans_le hV0)).1
  have hOut w (hw : w ∈ Icc V 0) :
      Ω (T,w) = E.OmegaEpsSq (T,w) ∧ r (T,w) = E.radiusEps (T,w) ∧ φ (T,w) = E.phiEps (T,w) := by
    have sub : Icc V 0 ⊆ Icc V V0 := Icc_subset_Icc_right hV0
    have hDeriv : derivWithin Hc (Icc V 0) w = derivWithin Hc (Icc V V0) w :=
      derivWithin_subset sub (uniqueDiffOn_Icc hV w hw)
        (hChart.contDiffOn.differentiableOn (by norm_num) w (sub hw))
    obtain ⟨hO,hR,hP⟩ := hOut₀ w (sub hw)
    change d.lapse (T,Hc w)*derivWithin Hc (Icc V V0) w = Gp w at hO
    obtain ⟨hRe,hPe,hOe⟩ := hExt w (sub hw)
    exact ⟨by change d.lapse (T,Hc w)*derivWithin Hc (Icc V 0) w = _
              rw [hDeriv,hO,hOe], hR.trans hRe, hP.trans hPe⟩
  have hIn := strip2B_suppliedIncomingValues hn hΛ htv hv hStar hV0 I hInt hData d hMax hQ hCentreQ
  refine ⟨hCover,hRefSol,?_⟩
  intro O R' P hO hout hin
  have hout' : ∀ w ∈ Icc V 0, O (T,w) = Ω (T,w) ∧ R' (T,w) = r (T,w) ∧ P (T,w) = φ (T,w) := by
    intro w hw
    obtain ⟨x,y,z⟩ := hout w hw
    obtain ⟨a,b,c⟩ := hOut w hw
    exact ⟨x.trans a.symm,y.trans b.symm,z.trans c.symm⟩
  have hin' : ∀ u ∈ Icc uIn T, O (u,V) = Ω (u,V) ∧ R' (u,V) = r (u,V) ∧ P (u,V) = φ (u,V) := by
    intro u hu
    obtain ⟨x,y,z⟩ := hin u hu
    obtain ⟨a,b,c⟩ := hIn u hu
    exact ⟨x.trans a.symm,y.trans b.symm,z.trans c.symm⟩
  have hPos := strip2B_suppliedRadiusPositive hu' hV hO hRefSol (fun p hp => (hEstimate p hp).1) hout' hin'
  exact strip2B_forSameCharacteristicData hu' hV hRefSol hEstimate hO hPos hout' hin'

/-- Prop. 6.5 bootstrap-dispersion (L.2672–2679) on the supplied
closed-strip solution. The two characteristic matches and the
same corrected A1–A4 rows are inherited from STRIP2-B. -/
theorem bootstrapDispersionOnSuppliedDevelopment {n : ℕ} (hn : 4 ≤ n) {Λ η A A₁ : ℝ}
    (hΛ : Λ < 0) (hη : 0 < η) (hη1 : η ≤ 1/(4*(n : ℝ))) (hA : 0 < A) (hA₁ : 1 ≤ A₁) :
    ∃ U > 0, ∃ e > 0, e ≤ 1/16 ∧ ∃ C > 0,
      ∀ {c eps uIn V0 : ℝ}, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      0 < eps → eps ≤ e → uIn ∈ Ico (-U) 0 → uIn ≤ uEps eps → 0 ≤ V0 →
      ∀ (I : NonCollapsingInteriorData (uEps eps) eps Λ)
        (E : NonCollapsingExteriorData I (epsilonSeam c Λ eps) (epsilonVSeam n c Λ eps) V0),
      let T := uEps eps
      let v := epsilonSeam c Λ eps
      let V := epsilonVSeam n c Λ eps
      let b := (cEps c eps)^2
      let m := (2*(n : ℝ)-1)*(1-eps)^2
      let F₁ := firstStrip c Λ uIn eps
      let D₀ := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D₀ I.OmegaSq I.radius I.phi →
      HasCenterData D₀ (phiCenterLog c) I.OmegaSq I.radius I.phi →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A I.OmegaSq I.radius I.phi →
      (∀ w ∈ Icc V 0, w < 0 → E.radius (T,w) = I.radius (Eiib299.chartW n (T,w))) →
      (∀ w ∈ Icc V 0, w < 0 → E.OmegaSq (T,w) =
        (2*(n : ℝ)*|w|^(2*(n : ℝ)-1))*I.OmegaSq (Eiib299.chartW n (T,w))) →
      (∀ w ∈ Icc V 0, w < 0 → E.phi (T,w) = I.phi (Eiib299.chartW n (T,w))) →
      F₁ ⊆ I.domainEps →
      IsDoubleNullSolution 3 Λ F₁ I.OmegaEpsSq I.radiusEps I.phiEps →
      (∀ p ∈ F₁,
        |I.radiusEps p-|p.1|/2| ≤ A₁*|p.1|^(b+2) ∧
        |partialU F₁ I.radiusEps p+1/2| ≤ A₁*|p.1|^2 ∧
        abs (partialU F₁ I.phiEps p-cEps c eps/|p.1|) ≤ A₁*|p.1|^(1-alphaEps c eps) ∧
        |(I.OmegaEpsSq p/partialV F₁ I.radiusEps p)/gammaA (cEps c eps) Λ p-1| ≤
          A₁*|p.1|^(2-alphaEps c eps)) →
      HasCenterData (kM uIn T v) (fun s => -((1-eps)*b0c n)*Real.log (-s))
        I.OmegaEpsSq I.radiusEps I.phiEps →
      IsDoubleNullSolution 3 Λ (kM uIn T v) I.OmegaEpsSq I.radiusEps I.phiEps →
      ∀ vStar, v < vStar → vStar < 0 →
      ∃ Rp Pp Gp : ℝ → ℝ,
      (∀ w ∈ Ico (b0VGamma n T) 0,
        Rp w = I.radiusEps (T,inverseOutgoingChart n w) ∧
        Pp w = I.phiEps (T,inverseOutgoingChart n w) ∧
        Gp w = outgoingJacobian n w*I.OmegaEpsSq (T,inverseOutgoingChart n w)) ∧
      (∀ w ∈ Icc V V0,
        Rp w = E.radiusEps (T,w) ∧ Pp w = E.phiEps (T,w) ∧ Gp w = E.OmegaEpsSq (T,w)) ∧
      let H := bnc01CommonCoordinate n vStar
      let F := Function.invFunOn H (Icc (b0VGamma n T) V0)
      let X := H V0
      let XL := fun x => (Rp (F x), Real.log (derivWithin F (Icc T X) x*Gp (F x)), Pp (F x))
      let aC := fun s => -((1-eps)*b0c n)*Real.log (-s)
      ∀ {τ : ℝ} {Ωc rc φc : ℝ × ℝ → ℝ},
      MixedData 3 Λ uIn T X τ aC XL Ωc rc φc →
      ∀ (d : BackwardDevelopment 3 Λ (kM uIn T X) (dataM uIn T X) centerLine aC
        (fun p => Real.exp (mixedDatum T aC XL p).2.1)
        (fun p => (mixedDatum T aC XL p).1) (fun p => (mixedDatum T aC XL p).2.2)),
      IsMaximalBackwardDevelopment d →
      let K := fun p : ℝ × ℝ => (p.1,H p.2)
      let R := strip2 uIn T V
      let Ω := fun p => d.lapse (K p)*derivWithin H (Icc V 0) p.2
      let r := d.radius ∘ K
      let φ := d.scalar ∘ K
      let gEnd := fun w => E.OmegaEpsSq (T,w)/partialV E.domainEps E.radiusEps (T,w)
      let rVEnd := fun w => partialV E.domain E.radius (T,w)
      R ⊆ K ⁻¹' d.domain ∧ IsDoubleNullSolution 3 Λ R Ω r φ ∧
      ∀ (O R' P : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 3 Λ R O R' P →
      (∀ w ∈ Icc V 0, O (T,w) = E.OmegaEpsSq (T,w) ∧
        R' (T,w) = E.radiusEps (T,w) ∧ P (T,w) = E.phiEps (T,w)) →
      (∀ u ∈ Icc uIn T, O (u,V) = outgoingJacobian n V * I.OmegaEpsSq (u,v) ∧
        R' (u,V) = I.radiusEps (u,v) ∧ P (u,V) = I.phiEps (u,v)) →
      let ψ' := stripPsi T V P
      ∀ p ∈ R, let γ := O p/partialV R R' p
        0 < R' p ∧ 0 < γ ∧ 0 < partialV R R' p ∧
        ((∫ t in V..p.2, (partialV R ψ' (p.1,t))^2) +
          (∫ s in p.1..T, ∫ t in V..p.2, |s|⁻¹*(partialV R ψ' (s,t))^2) ≤
          C*|p.1|^(2+(4*(n : ℝ)-1)/(8*(n : ℝ)^2)-2*η)) ∧
        ((∫ s in p.1..T, |s|^(c^2)*(partialU R ψ' (s,p.2))^2) ≤
          C*|p.1|^((5*(n : ℝ)-1)/(4*(n : ℝ)^2)-2*η)) ∧
        abs (|p.1|^b/γ-stripInvGammaWeight Λ b T gEnd p) ≤
          C*|p.1|^(2-alphaC c-η)*(|p.2|^m+|p.1|^(b+2)) ∧
        |partialV R R' p-stripDvRA Λ b T gEnd rVEnd p| ≤
          C*|p.1|^(2-alphaC c-η)*(|p.2|^m+|p.1|^(b+2)) :=
  strip2B_onSuppliedDevelopment hn hΛ hη hη1 hA hA₁

end CriticalCollapse.RrChainC
