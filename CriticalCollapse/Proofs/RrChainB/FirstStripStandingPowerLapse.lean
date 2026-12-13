module

public import CriticalCollapse.Proofs.RrChainB.FirstStripStandingLapse
public import CriticalCollapse.Proofs.RrChainB.FirstStripCleanMatchingPower
public import CriticalCollapse.Proofs.RrChainD.FirstStripCorrectedAnomaly

@[expose] public section

namespace CriticalCollapse.RrChainB

open Set B0 B0x287 Elem NCData EpsChainB DoubleNull RrChainA Rrx294 RrChainC RrChainD RiEps GammaCe Ri211

/-- RR-64-B1 (B1-ΩV), RR64B-CLOSE §4.4. The prescribed ambient
solution supplies the clean power-chart lapse derivative at every
matching point, using the exact chart constructed from its cone data. -/
theorem rr64B1_standingPowerLapseTrace {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, ∃ C > 0, ∃ J₀ > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      let t := uEps eps
      let c := b0c n
      let d := cEps c eps
      let a := d^2
      let b := 1-a
      let m := 1/(2*b)
      let I := regionIEps uIn t c Λ eps
      let S := firstStrip c Λ uIn eps
      let F := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
      let T := F '' S
      let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
      ∀ {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ},
        IsDoubleNullSolution 3 Λ D Ω r φ → UniqueDiffOn ℝ I → I ⊆ D →
        IsDoubleNullSolution 3 Λ S Ω r φ → S ⊆ D →
        HasCenterData I (phiCenterLog d) Ω r φ →
        (∀ v, (t,v) ∈ I →
          r (t,v) = rb (toUV n (t,v)) ∧ φ (t,v) = (1-eps)*φb (toUV n (t,v))) →
        let vEnd := epsilonSeam c Λ eps
        let V := firstStripPowerV c eps
        let L := fun q => Real.log (Ω (w q)/(b*(-(w q).2)^(b-1)))
        ∃ R : NonCollapsingSolutionData t vEnd eps Λ, ∃ z < V t,
          let J := Icc z (V vEnd)
          let H₀ := fun v => eps*(2-eps)*Real.log (2*partialV R.domain R.radius (t,v))
          let H := fun W => if V t < W then H₀ (outgoingPowerInverse m W)
            else H₀ (outgoingPowerInverse m (V t))
          let χ := renormalizedV H (V vEnd)
          R.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn ∧
          R.domainEps = I ∧ EqOn Ω R.OmegaEpsSq I ∧ EqOn r R.radiusEps I ∧ EqOn φ R.phiEps I ∧
          V t < V vEnd ∧ V vEnd < 0 ∧ MapsTo Prod.snd T J ∧ ContDiffOn ℝ 1 H J ∧
          χ (V vEnd) = V vEnd ∧
          (∀ W ∈ J, |H W| ≤ Real.log 2 ∧ |derivWithin H J W| ≤ J₀*eps) ∧
          ∀ u ∈ Icc uIn t,
            let p := (u,vCurveEps c Λ eps u)
            let q := F p
            q ∈ T ∧ |partialV T L q-derivWithin H J q.2| ≤ C*|q.2|^(m-1)*|u|^(-(1/2):ℝ) := by
  obtain ⟨UL,hUL,eL,heL,CL,hCL,HL⟩ := rr64B1_cleanCurveOfStandingBackground hn hΛ
  obtain ⟨J₀,hJ₀,HC⟩ := rr64b1_correctedChartOnStrip hn hΛ
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hΛ
  have hCutPos : 0 < rr63RegionICutoff hn hΛ :=
    (Classical.choose_spec (rrF1ChDef_uniformRegionIAnomaly hn hΛ)).1
  let U := min 1 (min UL (min UO (rr63RegionICutoff hn hΛ)))
  let e := min eL (1/16)
  let M := 2*(n:ℝ)
  have hM : 0 < M := by dsimp only [M]; positivity
  let C := M*(2+CL)
  refine ⟨U,lt_min zero_lt_one (lt_min hUL (lt_min hUO.1 hCutPos)),
    e,lt_min heL (by norm_num),C,by dsimp only [C]; positivity,J₀,hJ₀,?_⟩
  intro uIn hu V0 hV0 Ωb rb φb hSb hCb eps he t c d a b m I S F T w D Ω r φ hSol hI hID hStrip hSD hCI hTrace vEnd V L
  have hCut (B : ℝ) (hB : U ≤ B) : uIn ∈ Ico (-B) 0 :=
    ⟨(neg_le_neg hB).trans hu.1,hu.2⟩
  have heL' : eps ∈ Ioo (0:ℝ) (min eL (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min (min_le_left _ _) le_rfl)⟩
  have heO : eps ∈ Ioo (0:ℝ) (min (1/16) (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min (min_le_right _ _) le_rfl)⟩
  have hc := b0c_sq_eq n hn
  obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc₀ hc₁ he.1.le (heO.2.le.trans (min_le_left _ _))
  have ha : a < 1 := hShift.2.2.2.2.1.trans_lt hc₁
  have hd : d ≠ 0 := sq_pos_iff.mp (by linarith only [hShift.2.2.2.1])
  have ht : t < 0 := uEps_neg he.1
  have hvEnd : vEnd < 0 := vCurveEps_neg c Λ eps t hΛ hd ht
  have hVEnd : V vEnd < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hvEnd.ne) _)
  obtain ⟨_,hWidth,_⟩ := HO c hc uIn
    (hCut UO ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) eps heO
  obtain ⟨R,hRD,hRI,hRC,hΩEq,hrEq,hφEq,HLapse⟩ := HL uIn
    (hCut UL ((min_le_right _ _).trans (min_le_left _ _))) V0 hV0 Ωb rb φb hSb hCb eps heL'
    Ω r φ (Model2.isDoubleNullSolution_mono hSol hID hI) hCI hTrace
  obtain ⟨z,hz,hChart⟩ := HC c uIn eps hc
    (hCut _ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) heO R hRD hRC
  obtain ⟨hVE,hMap,hH,hEnd,HBounds⟩ := hChart
  refine ⟨R,z,hz,?_⟩
  intro J H₀ H χ
  refine ⟨hRD,hRI,hΩEq,hrEq,hφEq,hVE,hVEnd,hMap,hH,hEnd,?_,?_⟩
  · intro W hW
    obtain ⟨hLo,hHi,_,_,hSmall,_⟩ := HBounds W hW
    change (1/2:ℝ) ≤ Real.exp (-H W) at hLo
    have hU : -H W ≤ Real.log 2 := (Real.exp_le_exp.mp (by
      rw [Real.exp_log (by norm_num : (0:ℝ) < 2)]
      exact hHi))
    have hL : -Real.log 2 ≤ -H W := Real.exp_le_exp.mp (by
      rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 2)]
      simpa only [one_div] using hLo)
    exact ⟨abs_le.mpr ⟨by linarith only [hU],by linarith only [hL]⟩,hSmall⟩
  intro u hu' p q
  obtain ⟨hpI,hErr⟩ := HLapse u hu'
  have hS0 (p : ℝ × ℝ) (hp : p ∈ S) : p ∈ GarfExact.D0 :=
    ⟨((hWidth p.1 ⟨hp.1.1,hp.1.2.1⟩).trans_le hp.1.2.2.1).le,hp.2.trans_lt hvEnd⟩
  have hβ : 0 < 2-a*(a+1) := by
    have HH := mul_pos (sub_pos.mpr ha) (show 0 < a+2 by positivity)
    nlinarith only [HH]
  obtain ⟨hK,_⟩ := firstStripPower_coefficient_uniform (c := c) (eps := eps) hΛ
    hShift.2.2.2.1.le ha
  have hu₀ := hu'.2.trans_lt ht
  have hp₂ : p.2 < 0 := vCurveEps_neg c Λ eps u hΛ hd hu₀
  have hPower (x : ℝ) : negativePowerChart b (vCurveEps c Λ eps x) =
      -((curveCoeffEps c Λ eps)^b*|x|^(2-a*(a+1))) :=
    firstStripPower_matchingCurve hΛ hd x
  have hpS : p ∈ S := by
    have hOrder : |t| ≤ |u| := by rw [abs_of_neg ht,abs_of_neg hu₀]; exact neg_le_neg hu'.2
    have hMono := (negativePowerChart_diffeomorphism (sub_pos.mpr ha) 1).strictMonoOn
    refine ⟨⟨hu'.1,hu'.2,le_rfl,hp₂.le⟩,(hMono.le_iff_le hp₂ hvEnd).mp ?_⟩
    change negativePowerChart b (vCurveEps c Λ eps u) ≤ negativePowerChart b (vCurveEps c Λ eps t)
    rw [hPower u,hPower t]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hOrder hβ.le) hK.le)
  have hq : q ∈ T := ⟨p,hpS,rfl⟩
  have hu1 : |u| ≤ 1 := by
    rw [abs_of_neg hu₀]
    have huOne := (hCut 1 (min_le_left _ _)).1
    linarith only [hu'.1,huOne]
  have hMrel : 2*m = b⁻¹ := by dsimp only [m]; field_simp
  have hm : 0 < m := by dsimp only [m]; positivity
  have hScale : 1/(2*m) = b := by
    change 1/(2*(1/(2*b))) = b
    field_simp
  have hqV : q.2 = V p.2 := by
    change -(-p.2)^b = -|p.2|^(1/(2*m))
    rw [hScale,abs_of_neg hp₂]
  have hInverse : outgoingPowerInverse m q.2 = p.2 := by
    rw [hqV]
    exact rrF1ChDef_powerInverse_left hm hp₂
  let Ephys := if t < p.2 then eps*(2-eps)*
    (partialV R.domain (partialV R.domain R.radius) (t,p.2)/partialV R.domain R.radius (t,p.2))
    else 0
  have hH₁ := (HBounds q.2 (hMap hq)).2.2.2.2.2
  change derivWithin H J q.2 = (2*m*|outgoingPowerInverse m q.2|^a)*
    (if t < outgoingPowerInverse m q.2 then eps*(2-eps)*
      (partialV R.domain (partialV R.domain R.radius) (t,outgoingPowerInverse m q.2)/
        partialV R.domain R.radius (t,outgoingPowerInverse m q.2)) else 0) at hH₁
  rw [hInverse,hMrel] at hH₁
  have hUpper : b⁻¹ ≤ M := by
    have hIndex : 1-c^2 = (2*(n:ℝ))⁻¹ := by rw [hc]; field_simp; ring
    have hbM : M⁻¹ ≤ b := by dsimp only [M,b,a,d]; linarith only [hIndex,hShift.2.2.2.2.1]
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hM) hbM
  have hLE : Rij276.logLapseError Ω d = (fun z => Real.log (Ω z)-GarfExact.logLapse d z) := by
    funext z
    simp only [Rij276.logLapseError,GarfExact.lapse,Real.log_exp]
  change abs (partialV I (Rij276.logLapseError Ω d) p-Ephys) ≤
    CL*(|p.1|^(3/2+(a+1)/2-a*(a+1))*|p.2|^(-1/2:ℝ)) at hErr
  rw [hLE] at hErr
  exact ⟨hq,rr64B1_cleanMatchingPowerLapse hΛ he.1 hd ha hCL.le hUpper hSol
    hI hID hStrip hSD hS0 p ⟨hpI,hpS⟩ (hWidth u hu') hu1 Ephys _ hH₁ hErr⟩

end CriticalCollapse.RrChainB
