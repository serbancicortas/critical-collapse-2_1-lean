module

public import CriticalCollapse.Proofs.RrChainC.StripSourceDispersion
public import CriticalCollapse.Proofs.RrChainC.StripMixedEdges

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set B0 BnChainA Elem NCData GammaCe Rrx294 RrChainA Geom Gcc258 LocRi191 DoubleNull

/-- STRIP2-B (STRIP2-CLOSE §§2.1–2.10), application of the analytic
bootstrap to the prescribed common mixed development. It derives its
known coverage and both sets of characteristic reads from the prescribed
datum and the supplied first-strip solution and quantitative rows. -/
theorem strip2B_dispersionOnPrescribedMixed {n : ℕ} (hn : 4 ≤ n) {Λ η A A₁ : ℝ}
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
      let ψ := stripPsi T V φ
      R ⊆ K ⁻¹' d.domain ∧ IsDoubleNullSolution 3 Λ R Ω r φ ∧
      ∀ p ∈ R, let γ := Ω p/partialV R r p
        0 < r p ∧ 0 < γ ∧ 0 < partialV R r p ∧
        ((∫ t in V..p.2, (partialV R ψ (p.1,t))^2) +
          (∫ s in p.1..T, ∫ t in V..p.2, |s|⁻¹*(partialV R ψ (s,t))^2) ≤
          C*|p.1|^(2+(4*(n : ℝ)-1)/(8*(n : ℝ)^2)-2*η)) ∧
        ((∫ s in p.1..T, |s|^(c^2)*(partialU R ψ (s,p.2))^2) ≤
          C*|p.1|^((5*(n : ℝ)-1)/(4*(n : ℝ)^2)-2*η)) ∧
        abs (|p.1|^b/γ-stripInvGammaWeight Λ b T gEnd p) ≤
          C*|p.1|^(2-alphaC c-η)*(|p.2|^m+|p.1|^(b+2)) ∧
        |partialV R r p-stripDvRA Λ b T gEnd rVEnd p| ≤
          C*|p.1|^(2-alphaC c-η)*(|p.2|^m+|p.1|^(b+2)) := by
  obtain ⟨U,hU,e,he,he16,C,hC,hDisp⟩ := strip2B_sourceDispersion hn hΛ hη hη1 hA hA₁
  obtain ⟨_,_,Kmax,hKmax,hCoeff⟩ := rrP_uniformCurveCoefficient hn hΛ
  let U' := min U (min 1 (1/(2*Kmax)))
  have hU' : 0 < U' := lt_min hU (lt_min zero_lt_one (by positivity))
  refine ⟨U',hU',e,he,he16,C,hC,?_⟩
  intro c eps uIn V0 hc hep heE huIn hu hV0 I E T v V b m F₁ D₀
    hSol hCenter hCurve hr hΩ hφ hCov hF₁ hRows hCentreQ hQ vStar hv hStar
  have hn1 : 1 ≤ n := by omega
  have hParam := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hParam.1 hParam.2 hep.le (heE.trans he16)
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hShift.2.2.2.1])
  have hOldIn : uIn ∈ Ico (-U) 0 :=
    ⟨(neg_le_neg (min_le_left U _)).trans huIn.1,huIn.2⟩
  have hAbs : |uIn| ≤ U' := by rw [abs_of_neg huIn.2]; linarith only [huIn.1]
  have hAbs1 : |uIn| ≤ 1 := hAbs.trans ((min_le_right U _).trans (min_le_left _ _))
  have hAbsK : |uIn| ≤ 1/(2*Kmax) :=
    hAbs.trans ((min_le_right U _).trans (min_le_right _ _))
  have hExp : (1 : ℝ) ≤ (cEps c eps)^2+1 := le_add_of_nonneg_left (sq_nonneg (cEps c eps))
  have hPow : |uIn|^((cEps c eps)^2+1) ≤ |uIn| := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (abs_pos.mpr huIn.2.ne) hAbs1 hExp
  have hSmall : curveCoeffEps c Λ eps*|uIn|^((cEps c eps)^2+1) < 1 := by
    have hUpper := (hCoeff c eps hc hep.le (heE.trans he16)).2
    calc
      _ ≤ Kmax*|uIn| := mul_le_mul hUpper hPow (by positivity) hKmax.le
      _ ≤ Kmax*(1/(2*Kmax)) := mul_le_mul_of_nonneg_left hAbsK hKmax.le
      _ = 1/2 := by field_simp
      _ < 1 := by norm_num
  have hChart (w : ℝ) : Eiib299.chartW n (T,w) = (T,inverseOutgoingChart n w) := by
    rw [inverseOutgoingChart_eq_b0vOfV]
    change (T,-|w|^(2*n)) = (T,-|w|^(2*(n : ℝ)))
    rw [show 2*(n : ℝ) = ((2*n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hJac (w : ℝ) (hw : w < 0) : outgoingJacobian n w = 2*(n : ℝ)*|w|^(2*(n : ℝ)-1) := by
    rw [outgoingJacobian_sourceFormula n hw, Nat.cast_sub (by omega : 1 ≤ 2*n)]
    norm_num
  obtain ⟨Rp,Pp,Gp,hInt,hExt,hEdges⟩ := strip2B_prescribedMixedEdges hn hΛ hep hce
    hu hSmall hv hStar hV0 I E
    (fun w hw => hChart w ▸ hr w ⟨hw.1,hw.2.le⟩ hw.2)
    (fun w hw => hChart w ▸ hφ w ⟨hw.1,hw.2.le⟩ hw.2)
    (fun w hw => by rw [hJac w hw.2,← hChart w]; exact hΩ w ⟨hw.1,hw.2.le⟩ hw.2)
  refine ⟨Rp,Pp,Gp,hInt,hExt,?_⟩
  intro H F X XL aC τ Ωc rc φc hData d hMax
  obtain ⟨hSeam,hTop,hχ,hKnown,hOut,hIn⟩ := hEdges hData d hMax hQ hCentreQ hF₁.2.1
  exact hDisp hc hep heE hOldIn hu hV0 I E hSol hCenter hCurve hr hΩ hφ hCov hF₁ hRows
    hData d hMax hSeam hTop hχ hKnown hOut hIn

end CriticalCollapse.RrChainC
