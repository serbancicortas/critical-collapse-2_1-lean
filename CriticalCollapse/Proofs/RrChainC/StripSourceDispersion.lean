module

public import CriticalCollapse.Proofs.RrChainC.StripMixedDispersion
public import CriticalCollapse.Proofs.RrChainC.StripIncomingSource
public import CriticalCollapse.Proofs.RrChainC.StripLandedWeights
public import CriticalCollapse.Proofs.RrChainC.StripWidthInputs
public import CriticalCollapse.Proofs.RrChainC.StripOutgoingScalar
public import CriticalCollapse.Proofs.RrChainC.StripConeIdentification

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set Elem NCData GammaCe Rrx294 RrChainA Geom Gcc258 LocRi191 DoubleNull

/-- STRIP2-B (STRIP2-CLOSE §§2.1–2.10). On the mixed development
containing the first strip, apply the strip-2 bootstrap to the physical
traces. The approximate bounds, width powers, outgoing slope and scalar
datum are derived from the original source data. One fixed coefficient
works for all four dispersion estimates. -/
theorem strip2B_sourceDispersion {n : ℕ} (hn : 4 ≤ n) {Λ η A A₁ : ℝ}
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
      ∀ {X τ : ℝ} {aC : ℝ → ℝ} {XL : ℝ → ℝ × ℝ × ℝ} {Ωc rc φc : ℝ × ℝ → ℝ},
      MixedData 3 Λ uIn T X τ aC XL Ωc rc φc →
      ∀ (d : BackwardDevelopment 3 Λ (kM uIn T X) (dataM uIn T X) centerLine aC
        (fun p => Real.exp (mixedDatum T aC XL p).2.1)
        (fun p => (mixedDatum T aC XL p).1) (fun p => (mixedDatum T aC XL p).2.2)),
      IsMaximalBackwardDevelopment d →
      ∀ {χ χi : ℝ → ℝ}, T < χ V → χ 0 ≤ X →
      IsIncrDiffeoOn 4 χ χi (Icc V 0) (Icc (χ V) (χ 0)) →
      (kM uIn T X ∩ {p : ℝ × ℝ | p.2 ≤ χ V}) ⊆ d.domain →
      let K := fun p : ℝ × ℝ => (p.1,χ p.2)
      let R := strip2 uIn T V
      let D := R ∩ K ⁻¹' d.domain
      let Ω := fun p => d.lapse (K p)*derivWithin χ (Icc V 0) p.2
      let r := d.radius ∘ K
      let φ := d.scalar ∘ K
      (∀ w ∈ Icc V 0, Ω (T,w) = E.OmegaEpsSq (T,w) ∧
        r (T,w) = E.radiusEps (T,w) ∧ φ (T,w) = E.phiEps (T,w)) →
      (∀ u ∈ Icc uIn T, r (u,V) = I.radiusEps (u,v) ∧
        partialU D r (u,V) = partialU F₁ I.radiusEps (u,v) ∧
        partialU D φ (u,V) = partialU F₁ I.phiEps (u,v) ∧
        Ω (u,V)/partialV D r (u,V) = I.OmegaEpsSq (u,v)/partialV F₁ I.radiusEps (u,v)) →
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
  obtain ⟨UW,hUW,_,AW,hAW,HW⟩ := strip2B_landedWeights hn hΛ
  obtain ⟨K,hK,e,he,he16,HWidth⟩ := strip2B_widthInputs hn hΛ
  obtain ⟨UO,hUO,CO,hCO,HO⟩ := strip2B_outgoingScalar_of_curveData n hn Λ hΛ A hA
  obtain ⟨UI,hUI,_,CI,hCI,HI⟩ := strip2B_incomingSource hn hΛ hA₁
  let AWI := max AW CI
  have hAWI : 1 ≤ AWI := hAW.trans (le_max_left _ _)
  have hAW0 : 0 < AW := zero_lt_one.trans_le hAW
  obtain ⟨C,hC,UM,hUM,_,HM⟩ := strip2B_mixedDispersion (P := AW) hn hη hη1 hΛ
    hK hAWI (show 0 ≤ K^(2*(n : ℝ)) by positivity) hCI.le hCI.le hCO.le
  let U := min (min UW UO) (min UI UM)
  refine ⟨U,lt_min (lt_min hUW hUO) (lt_min hUI hUM),e,he,he16,C,hC,?_⟩
  intro c eps uIn V0 hc hep hepE huIn hu hV0 I E T v V b m F₁ D₀
    hs hd hCurve hr hΩ hφ hCov hS₁ hRows X τ aC XL Ωc rc φc hData d hMax
    χ χi hSeam hTop hχ hKnown F R D Ω r φ hOut hIn gEnd rVEnd ψ
  have huW : U ≤ UW := (min_le_left _ _).trans (min_le_left _ _)
  have huO : U ≤ UO := (min_le_left _ _).trans (min_le_right _ _)
  have huI : U ≤ UI := (min_le_right _ _).trans (min_le_left _ _)
  have huM : U ≤ UM := (min_le_right _ _).trans (min_le_right _ _)
  have hep16 := hepE.trans he16
  have hT := uEps_neg hep
  have hV := (rrP_actualVSeamUnit I E hep).1
  obtain ⟨ha,_,hz,hd1,hd2⟩ := strip2B_sourceExponents (eta := η) hn hc
  obtain ⟨habsT,habsV,hV1,hWidth,hPower⟩ := HWidth hc hep hepE I E
  have hNT : -|T| = T := by rw [abs_of_neg hT,neg_neg]
  have hNV : -|V| = V := by rw [abs_of_neg hV,neg_neg]
  have H := @HM |T| uIn |V| b m X τ habsT (by linarith only [huIn.1,huM])
    habsV hV1 (sq_nonneg (cEps c eps)) hWidth hPower aC XL Ωc rc φc
  rw [hNT,hNV] at H
  obtain ⟨hSol,hCl,hPast,hOutDom,hRpos,_⟩ := strip2B_mixedChart d hData.u_lt hV hSeam hTop hχ
  have hOutPhys := strip2B_outgoingIdentification E hV hV0 hSol hOutDom hOut
  have hOutScalar := HO c hc uIn ⟨by linarith only [huIn.1,huO],huIn.2⟩ eps hep
    (hep16.trans (by norm_num)) hu V0 hV0 I E hs hd hCurve hφ
  have hrV := strip2B_outgoingSlopePositive hΛ.le hSol inter_subset_left hPast
    (fun p hp => (hRpos p hp).le)
    (fun w hw => (hOutPhys w hw).2.2.1 ▸ (hOutPhys w hw).1)
  have hPos (u : ℝ) (huN : u ∈ Icc uIn T) : 0 < Ω (u,V)/partialV D r (u,V) := by
    have hp : (u,V) ∈ D := ⟨⟨huN.1,huN.2,le_rfl,hV.le⟩,
      hKnown ⟨⟨huN.1,huN.2,huN.2.trans hSeam.le,
        ((hχ.strictMonoOn.monotoneOn (left_mem_Icc.mpr hV.le) (right_mem_Icc.mpr hV.le) hV.le).trans hTop)⟩,show χ V ≤ χ V from le_rfl⟩⟩
    exact div_pos (hSol.2.2.2.2.2.1 _ hp) (hrV _ hp)
  have hIncoming := HI hc hep hep16 (by linarith only [huIn.1,huI]) hu hV0 I E
    hCov hS₁ hRows hIn hPos
  have hApprox := HW hc hep hep16 ⟨by linarith only [huIn.1,huW],huIn.2⟩
    hu hV0 I E hs hd hr hΩ
  have hbEq : 2*((n : ℝ)-1)+1 = 2*(n : ℝ)-1 := by ring
  have hZ : (6*(n : ℝ)⁻¹-((n : ℝ)⁻¹)^2)/4-η = 2-alphaC c-η := hz
  have H' := H hData d hMax hSeam hTop hχ hKnown (gEnd := gEnd) (rVEnd := rVEnd)
    (fun w hw => ⟨(hOutPhys w hw).1,(hOutPhys w hw).2.1,(hOutPhys w hw).2.2.1⟩)
    (fun w hw => by rw [← ha,(hOutPhys w hw).2.2.2]; exact hOutScalar w hw)
    (fun u hp => by
      obtain ⟨h1,h2,h3,h4⟩ := hIncoming u ⟨hp.1.1,hp.1.2.1⟩
      exact ⟨h1,h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
        h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)),h4⟩)
    (fun p hp => by
      rw [← ha,hbEq]
      obtain ⟨h1,h2,h3,h4,_,_⟩ := hApprox p hp
      have hA0 : 0 < AWI := zero_lt_one.trans_le hAWI
      have hle : AW ≤ AWI := le_max_left _ _
      have hw : 0 < |p.1|^(c^2+2)+|p.2|^(2*(n : ℝ)-1) := by
        exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (abs_pos.mpr
          (hp.2.1.trans_lt hT).ne) _) (by positivity)
      exact ⟨(div_le_div_of_nonneg_left hw.le hAW0 hle).trans h1,
        h2.trans (mul_le_mul_of_nonneg_right hle hw.le),
        (div_le_div_of_nonneg_left (by positivity) (mul_pos hAW0 hw)
          (mul_le_mul_of_nonneg_right hle hw.le)).trans h3,
        h4.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hle (by positivity)) hw.le)⟩)
    (fun p hp => ⟨(hApprox p hp).2.2.2.2.1,(hApprox p hp).2.2.2.2.2⟩)
  dsimp only at H'
  rw [← ha,hd1,hd2,hZ] at H'
  simpa only [abs_of_neg hT] using H'

end CriticalCollapse.RrChainC
