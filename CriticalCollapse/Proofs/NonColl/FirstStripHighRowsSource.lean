module

public import CriticalCollapse.Proofs.NonColl.FirstStripPowerHighRows
public import CriticalCollapse.Proofs.CondRR_64_B2.SideEstimates
public import CriticalCollapse.Proofs.NonColl.LandedBackgroundJetCompatibility
public import CriticalCollapse.Proofs.NonColl.CentreNormalization
public import CriticalCollapse.Proofs.BnChainA.PrescribedConeUniqueness
public import CriticalCollapse.Proofs.RiiOwnerA.ContinuationGeometry

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Function DoubleNull Cond Cond.FirstStripFrozen NCData Elem B0 B0x287 B0ChainB BnChainA EpsChainB
  Gcc258 Geom Rrx294 RrChainA RrChainB RrChainC FrontierSIDES LocRi191 GammaCe

/-- Graph node P:main-noncollapsing-proposition, the three high M2
outgoing rows in the first strip (TeX L.2399, L.2565). Every classical
realization of the prescribed centre and cone data covering the lower
polygon has the power-chart bounds with the actual background anomaly
and a parameter-only coefficient. -/
theorem mainNoncollapsing_firstStripHighRowsOfSource
    {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ δ > 0, ∃ C > 0,
      ∀ a ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      ((IsDoubleNullSolution 3 Λ (b0P n a V₀) Ωb rb φb ∧
        (∀ k : ℕ,
          ContDiffOn ℝ k (paperLapse n Ωb) (b0D a) ∧
          ContDiffOn ℝ k (fun p => rb (toUV n p)) (b0D a) ∧
          ContDiffOn ℝ k (fun p => φb (toUV n p)) (b0D a)) ∧
        ∀ u ∈ Ico a 0,
          rb (u,b0VGamma n u) = 0 ∧ hawkingMass Λ (b0P n a V₀) Ωb rb (u,b0VGamma n u) = 0 ∧
          φb (u,b0VGamma n u) = -b0c n*Real.log (-u) ∧
          partialV (b0P n a V₀) rb (u,b0VGamma n u) /
            (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)) = 1/2)) →
      ∀ eps ∈ Ioo (0:ℝ) (min δ (eps1 a)),
        let c := b0c n
        let t := uEps eps
        let X := epsilonSeam c Λ eps
        let S := firstStrip c Λ a eps
        let B := kM a t X
        let d := cEps c eps
        let q := 1-d^2
        let m := firstStripIndex c eps
        let T := (fun p : ℝ × ℝ => (p.1,negativePowerChart q p.2)) '' S
        let w := fun p : ℝ × ℝ => (p.1,negativePowerChart q⁻¹ p.2)
        let H := hHatFn c Λ a eps (rb ∘ toUV n)
        let uc := fun v : ℝ => inverseEpsilonCurve c Λ eps (negativePowerChart q⁻¹ v)
        ∀ D : Set (ℝ × ℝ), ∀ Ω r φ : ℝ × ℝ → ℝ,
          B ⊆ D →
          IsDoubleNullSolution 3 Λ D Ω r φ →
          HasCenterData D (phiCenterLog d) Ω r φ →
          (∀ v ∈ Icc t X, r (t,v) = rb (toUV n (t,v)) ∧
            φ (t,v) = (1-eps)*φb (toUV n (t,v))) →
          let R := r ∘ w
          let L := fun p => Real.log (Ω (w p)/(q*(-(w p).2)^(q-1)))-H p.2
          ∀ p ∈ T, p.2 ≠ firstStripPowerV c eps t →
            let U := |p.1|
            let V := |p.2|
            |dVh3 T H R p| ≤ C*(U^(3*d^2+4)+U^(d^2+2)*V^(m-2)*|uc p.2|^(-(1/2):ℝ)+V^(2*m-3)) ∧
            |dVh3 T H L p| ≤ C*(U^(3*d^2+3)+V^(m-2)*|uc p.2|^(-(1/2):ℝ)+V^(m-3)*U^(-(1/2):ℝ)) ∧
            |dVh4 T H R p| ≤ C*(U^(4*d^2+5)+U^(d^2+2)*V^(m-2)*|uc p.2|^(-(1/2):ℝ)+V^(m-3)) := by
  obtain ⟨UB,hUB,eB,heB,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hB1⟩ :=
    rr64B1_constructedSourceContract hn hΛ 0 le_rfl
  obtain ⟨C,hC,US,hUS,eS,heS,hSides⟩ := rr64B2_openSideBounds_on_SIDES_range hn hΛ
  obtain ⟨UD,hUD,hDomain⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  let U := min UB (min US (min UD (1/2)))
  let δ := min eB (min eS (min (1/(200*(n:ℝ)^2)) (1/16)))
  refine ⟨U,lt_min hUB (lt_min hUS (lt_min hUD (by norm_num))),δ,
    lt_min heB (lt_min heS (lt_min (by positivity) (by norm_num))),
    C * (2:ℝ)^(2*(n:ℝ)),by positivity,?_⟩
  intro a ha V₀ hV₀ Ωb rb φb hB eps hε c t X S B d q m T w H uc D Ω r φ hBand hGlobal hAxis hConeData
  have hCut {u : ℝ} (hu : U ≤ u) : a ∈ Ico (-u) 0 :=
    ⟨(neg_le_neg hu).trans ha.1,ha.2⟩
  have hεCut {e : ℝ} (he : δ ≤ e) : eps ∈ Ioo 0 (min e (eps1 a)) :=
    ⟨hε.1,hε.2.trans_le (min_le_min he le_rfl)⟩
  have he16 : eps ≤ 1/16 := (hε.2.le.trans (min_le_left _ _)).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hGrid : eps ≤ 1/(200*(n:ℝ)^2) := (hε.2.le.trans (min_le_left _ _)).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha1 : -1 < a := by
    have hu : U ≤ 1/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [hu,ha.1]
  have hat : a < t := ((bn01_between_iff ha.2 ha1 hε.1).2
    (hε.2.trans_le (min_le_right _ _))).1
  have ht : t < 0 := uEps_neg hε.1
  have hc := b0c_sq_eq n hn
  obtain ⟨hca,hcb⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hca hcb hε.1.le he16
  have hd₀ : 3/4 ≤ d^2 := hShift.2.2.2.1.le
  have hd₁ : d^2 < 1 := hShift.2.2.2.2.1.trans_lt hcb
  have hd : d ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le hd₀)
  have hX : X < 0 := vCurveEps_neg c Λ eps t hΛ hd ht
  obtain ⟨hm,hmN⟩ := mainNoncollapsing_firstStripIndexBounds hn hε.1.le hGrid
  have hmpos : 0 < m := one_div_pos.mpr (mul_pos two_pos (sub_pos.mpr hd₁))
  obtain ⟨hPaper,hCentre⟩ := nonCollapsingDataDefinition_smoothPaperBackground hn hΛ ha.2 hV₀ hB
  obtain ⟨_,_,_,_,_,_,dev,_,hGu,hID,_,hData,hCover,hSD,_,_,_,_,_,_,
      source,z,hz,_,hSourceG,hΩG,hrG,hφG,hE,hMap,_,_,hSmall,_⟩ :=
    hB1 a (hCut (min_le_left _ _)) V₀ hV₀ Ωb rb φb hB.1 hCentre eps
      (hεCut (min_le_left _ _))
  let G := regionIEps a t c Λ eps
  have hGsub : G ⊆ B := fun _ hp => dev.sub (hID hp)
  have hSsub : S ⊆ B := fun _ hp => dev.sub (hSD hp)
  have hUnion : G ∪ S = B := (rr64B2_polygonGeometry (uIn := a) hX hGsub hSsub).1
  have hPB := gtContU_uniqueDiff_kM hat source.hab
  have hBase := Model2.isDoubleNullSolution_mono dev.solution hCover hPB
  have hSolution := Model2.isDoubleNullSolution_mono hGlobal hBand hPB
  have hCentreData := RiiOwnerB.centerData_restrict (gtContU_solution_two hGlobal) hPB hBand hAxis
  have hUnited : IsDoubleNullSolution 3 Λ (G ∪ S) Ω r φ := hUnion.symm ▸ hSolution
  have hCenFull := nonCollapsingDataDefinition_centerNormalization hat
    (a := phiCenterLog d) (fun x hx => by
      have hx₀ := hx.2.trans_lt ht
      exact ((Real.differentiableAt_log (neg_ne_zero.mpr hx₀.ne)).comp x
        differentiableAt_id.neg).const_mul _) dev
  have hCenBase := RiiOwnerB.centerData_restrict (gtContU_solution_two dev.solution) hPB hCover hCenFull
  have hTop (v : ℝ) (hv : v ∈ Icc t X) : (t,v) ∈ G := by
    change (t,v) ∈ regionIEps a (uEps eps) (b0c n) Λ eps
    rw [← hSourceG]
    exact source.coneEps v hv
  have hTopBg : ∀ v ∈ Icc t X, (t,v) ∈ b0D a :=
    fun _ hx => ⟨hat.le,hx.1,hx.2.trans_lt hX⟩
  have hSlope : ∀ p ∈ b0D a, 0 < partialV (b0D a) (rb ∘ toUV n) p :=
    fun p hp => (by norm_num : (0:ℝ) < 1/2).trans_le
      (b0Mono_fromSolution_of_inputs hn hΛ ha.2 hV₀ hB p hp).2.1
  have hSlopeR (v : ℝ) (hv : v ∈ Icc t X) : 0 < partialV B r (t,v) := by
    have hTopP : ∀ v ∈ Icc t X, (t,v) ∈ B := fun v hv => hGsub (hTop v hv)
    have hR := trace_hasDerivWithinAt hTopP
      (hSolution.2.2.2.1.differentiableOn (by norm_num) _ (hTopP v hv))
    have hRb := trace_hasDerivWithinAt hTopBg
      ((hPaper 3 (by decide)).2.2.2.1.differentiableOn (by norm_num) _ (hTopBg v hv))
    have hEq := (uniqueDiffOn_Icc source.hab v hv).eq_deriv _ hR
      (hRb.congr_of_mem (fun v hv => (hConeData v hv).1) hv)
    rw [hEq]
    exact hSlope _ (hTopBg v hv)
  have hPos {Ω r φ : ℝ × ℝ → ℝ} (h : HasCenterData B (phiCenterLog d) Ω r φ)
      (p : ℝ × ℝ) (hp : p ∈ B) (hoff : p ∉ centerLine) : 0 < r p :=
    lt_of_le_of_ne (h.1 p hp).1 (Ne.symm fun hz => hoff ((h.1 p hp).2.mp hz))
  have hDiag {Ω r φ : ℝ × ℝ → ℝ} (h : HasCenterData B (phiCenterLog d) Ω r φ)
      (p : ℝ × ℝ) (hp : p ∈ B ∩ centerLine) :
      r p = 0 ∧ partialV B r p = 1/2 ∧ Ω p = 1 ∧ φ p = phiCenterLog d p.1 :=
    ⟨(h.1 p hp.1).2.mpr hp.2, (h.2 p hp.1 hp.2).1,
      (h.2 p hp.1 hp.2).2.2.2.2.1, (h.2 p hp.1 hp.2).2.1⟩
  obtain ⟨hΩ,hR,hP⟩ := bnasm_covered_cone_uniqueness hΛ hat source.hab hSolution hBase
    (hPos hCentreData) (hPos hCenBase) (hDiag hCentreData) (hDiag hCenBase) hSlopeR
    (fun v hv => ⟨(hData v (hTop v hv)).1.trans (hConeData v hv).1.symm,
      (hData v (hTop v hv)).2.trans (hConeData v hv).2.symm⟩)
  have hCen : HasCenterData G (phiCenterLog d) Ω r φ :=
    RiiOwnerB.centerData_restrict (gtContU_solution_two hSolution) hGu hGsub hCentreData
  have hData' (v : ℝ) (hv : (t,v) ∈ G) :
      r (t,v) = rb (toUV n (t,v)) ∧ φ (t,v) = (1-eps)*φb (toUV n (t,v)) :=
    ⟨(hR (hGsub hv)).trans (hData v hv).1,(hP (hGsub hv)).trans (hData v hv).2⟩
  have hPower := rr64B2_powerSolution_of_physicalUnion hΛ hε.1 hat hd₀ hd₁ hUnited
  have hSourceRows := hSides a (hCut ((min_le_right _ _).trans (min_le_left _ _)))
    V₀ hV₀ Ωb rb φb hB.1 hCentre eps
    (hεCut ((min_le_right _ _).trans (min_le_left _ _))) hat.le he16
    Ω r φ (gtContU_solution_two hUnited) hCen hData' source z hz hSourceG
    ((hΩ.mono hGsub).trans hΩG) ((hR.mono hGsub).trans hrG) ((hP.mono hGsub).trans hφG) hMap
  let Q := firstStripPowerV c eps
  let E := conePowerAnomaly source m
  let J := Icc z (Q X)
  have hEqDom : CriticalCollapse.regionI c Λ a ∪ CriticalCollapse.regionII c Λ a = b0D a :=
    hDomain c hc a (hCut ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hTrace : EqOn (fun v => source.radius (t,v)) (fun v => rb (toUV n (t,v))) (Icc t X) :=
    fun v hv => (source.radius_data v hv).symm.trans
      ((hrG (hTop v hv)).symm.trans (hData v (hTop v hv)).1)
  have hDer (v : ℝ) (hv : v ∈ Icc t X) :
      partialV source.domain source.radius (t,v) = partialV (b0D a) (rb ∘ toUV n) (t,v) := by
    have hs := trace_hasDerivWithinAt source.cone
      (source.solution.2.2.2.1.differentiableOn (by norm_num) _ (source.cone v hv))
    have hb := trace_hasDerivWithinAt hTopBg
      ((hPaper 3 (by decide)).2.2.2.1.differentiableOn (by norm_num) _ (hTopBg v hv))
    exact (uniqueDiffOn_Icc source.hab v hv).eq_deriv _ hs (hb.congr_of_mem hTrace hv)
  have hQneg (v : ℝ) (hv : v < 0) : Q v < 0 :=
    neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _)
  have hEH : EqOn E H J := by
    intro v hv
    have hvneg := hv.2.trans_lt (hQneg X hX)
    have hvt : outgoingPowerInverse m (Q t) = t := rrF1ChDef_powerInverse_left hmpos ht
    have hvX : outgoingPowerInverse m (Q X) = X := rrF1ChDef_powerInverse_left hmpos hX
    have hOrd := (rrF1ChDef_powerInverseGeometry hmpos).2
    have hSide : Q t < v ↔ t < outgoingPowerInverse m v := by
      have h := (hOrd.lt_iff_lt (hQneg t ht) hvneg).symm
      rwa [hvt] at h
    have hvEq : -|v|^(2*m) = outgoingPowerInverse m v := by
      rw [abs_of_neg hvneg]
      rfl
    change (if Q t < v then
        eps*(2-eps)*Real.log (2*partialV source.domain source.radius (t,outgoingPowerInverse m v)) else
        eps*(2-eps)*Real.log (2*partialV source.domain source.radius (t,outgoingPowerInverse m (Q t)))) =
      if t < -|v|^(2*m) then
        eps*(2-eps)*Real.log (2*partialV (CriticalCollapse.regionI c Λ a ∪
          CriticalCollapse.regionII c Λ a) (rb ∘ toUV n) (t,-|v|^(2*m))) else 0
    rw [hvEq,hEqDom]
    by_cases hlt : Q t < v
    · have hvIn : outgoingPowerInverse m v ∈ Icc t X :=
        ⟨(hSide.mp hlt).le,hvX ▸ hOrd.monotoneOn hvneg (hQneg X hX) hv.2⟩
      simp only [ite_eq_left hlt,ite_eq_left (hSide.mp hlt),hDer _ hvIn]
    · have hHalf : partialV (b0D a) (rb ∘ toUV n) (t,t) = 1/2 :=
        (hCentre.2 (t,t) ⟨hat.le,le_rfl,ht⟩ rfl).1
      simp only [ite_eq_right hlt,ite_eq_right (fun h => hlt (hSide.mpr h)),hvt,
        hDer t (left_mem_Icc.mpr source.hab.le)]
      rw [hHalf]
      norm_num
  have hSmooth (p : ℝ × ℝ) (hp : p ∈ T) (hpNe : p.2 ≠ Q t) : ContDiffAt ℝ 3 H p.2 := by
    have hv := (hMap hp).2.trans_lt (hQneg X hX)
    apply mainNoncollapsing_anomaly_contDiffAt hv hat.le hEqDom (hPaper 3 (by decide)).2.1
      (hPaper 3 (by decide)).2.2.2.1 hSlope
    change t ≠ -|p.2|^(2*m)
    rw [abs_of_neg hv]
    have hvt : outgoingPowerInverse m (Q t) = t := rrF1ChDef_powerInverse_left hmpos ht
    have h := (rrF1ChDef_powerInverseGeometry hmpos).2.injOn.ne (hQneg t ht) hv hpNe.symm
    rwa [hvt] at h
  apply firstStripHighRows_onPowerChart hΛ hε.1 hat hd₀ hd₁ source hC.le hm hmN hz hE
    (fun v hv => (hSmall v hv).1) hEH hMap hSmooth hPower
  intro right guard Tside corrected p hp U W
  obtain ⟨x,hx,rfl⟩ := hp
  have hxNeg := hx.1.2.trans_lt hX
  have hBack : negativePowerChart q⁻¹ (negativePowerChart q x.2) = x.2 :=
    negativePowerChart_inverse (sub_ne_zero.mpr hd₁.ne') hxNeg
  have hUC : -( |negativePowerChart q x.2| / (curveCoeffEps c Λ eps)^q)^(1/(2-alphaC d)) =
      inverseEpsilonCurve c Λ eps x.2 := rr64B2_matchingCurveWeight hΛ hd₀ hd₁ hxNeg
  have hWeight : inverseEpsilonCurve c Λ eps
      (negativePowerChart (1-(cEps c eps)^2)⁻¹ (negativePowerChart (1-(cEps c eps)^2) x.2)) =
      -( |negativePowerChart q x.2| / (curveCoeffEps c Λ eps)^q)^(1/(2-alphaC d)) :=
    (congrArg (inverseEpsilonCurve c Λ eps) hBack).trans hUC.symm
  obtain ⟨_,_,_,_,_,_,_,_,h₃,_,hL₃,h₄⟩ := hSourceRows right _ (mem_image_of_mem _ hx)
  simpa only [iterate_succ_apply',iterate_zero_apply,U,W,corrected,Tside,guard,
    Function.comp_def,c,d,q,hWeight] using And.intro h₃ (And.intro hL₃ h₄)

end CriticalCollapse.NonColl
