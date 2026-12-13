module

public import CriticalCollapse.Proofs.Skel.RR_64_B2_SEAM
public import CriticalCollapse.Proofs.FrontierSIDES.Source
public import CriticalCollapse.Proofs.RrChainB.ChartInheritedRange
public import CriticalCollapse.Proofs.CondRR_64_B2_SEAM.SourceAnomaly
public import CriticalCollapse.Proofs.CondRR_64_B2_SEAM.AnomalyComparison
public import CriticalCollapse.Proofs.CondRR_64_B2_SEAM.PrescribedPower
public import CriticalCollapse.Proofs.CondRR_64_B2_SEAM.Correction
public import CriticalCollapse.Proofs.CondRR_64_B2_SEAM.GroupOne
public import CriticalCollapse.Proofs.CondRR_64_B2_SEAM.GroupOneReadings
public import CriticalCollapse.Proofs.CondRR_64_B2_SEAM.SideGeometry
public import CriticalCollapse.Proofs.CondRR_64_B2_SEAM.Bondi
public import CriticalCollapse.Proofs.CondRR_64_B2_SEAM.Weights

@[expose] public section

namespace CriticalCollapse.FrontierW70

open Set Filter Cond B0 B0x287 NCData Elem EpsChainB GammaCe Ri211 Rrx294
  RrChainA RrChainB RrChainC Gt36 DoubleNull
open scoped Topology

set_option autoImplicit false

set_option linter.unusedVariables false in
/-- Graph node RR-64-B2-SEAM (C23 §5.5 and RR64B-CLOSE §2.5): the
conditional proof in CondRR_64_B2_SEAM/Main.lean specialized to the audited
zero-loss B1 cutoffs. Mixed-development uniqueness supplies the common
power-chart derivatives for the supplied solution on the first strip. -/
theorem rr64b2Seam_of_skel
    (h_RR_64_B2_SIDES : type_of% @FrontierSIDES.rr64b2Sides_source)
    (h_SEAM_C3_S1 : Skel.SEAM_C3_S1) : Skel.RR_64_B2_SEAM := by
  clear h_RR_64_B2_SIDES h_SEAM_C3_S1
  intro n Λ hn hΛ
  obtain ⟨Cr,hCr,Hi,hHi,Cφ,hCφ,hPower⟩ := rr64b2Seam_prescribedPowerSolution hn hΛ
  let hFixed := rr64B1_constructedSourceContract hn hΛ 0 le_rfl
  let M := hFixed.choose
  let A₁ := 1+Cr*(max 1 M)^3
  let F₁ := (2:ℝ)^(2*(n:ℝ))
  let C₀ := (2*(n:ℝ))^2*|Λ|
  let C := C₀*(1+Hi*F₁+Real.sqrt A₁*Cφ*F₁)
  have hC₀ : 0 < C₀ := by
    have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact mul_pos (by positivity : 0 < (2*(n:ℝ))^2) (abs_pos.mpr hΛ.ne)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro hRR U e uIn hu V₀ hV₀ Ωb rb φb hSb hCb eps he c t G B
    Ω r φ hSol hCtr hCone src z hz _hSrcD hSrcG _hSrcΩ hSrcR _hSrcφ
    d b m σ Vend J H₀ H χ P F T w inv wHat R Φ O Lbar rHat φHat ΩHat LHat hH hMap
    Bleft Bright Jleft Jright g j Q rVV φVV φuVV LuV ruuV ruVV LuVV
  have hCap : e ≤ (1:ℝ)/16 := hRR.choose_spec.2.choose_spec.2.1
  have he16 : eps ≤ 1/16 := he.2.le.trans ((min_le_left _ _).trans hCap)
  have hc := b0c_sq_eq n hn
  obtain ⟨hcLow,hcHigh⟩ := rrP_sourceParameterBounds hn hc
  have hdPar := rrP_parameterShifts hcLow hcHigh he.1.le he16
  have ha₀ : 3/4 ≤ d^2 := hdPar.2.2.2.1.le
  have ha₁ : d^2 < 1 := hdPar.2.2.2.2.1.trans_lt hcHigh
  have hd : d ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha₀)
  have hb : 0 < b := sub_pos.mpr ha₁
  have hm : 1 ≤ m := (le_div_iff₀ (by positivity : 0 < 2*b)).2
    (by dsimp only [b]; linarith)
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  have hmN : m ≤ (n:ℝ) := by
    have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hIndex : 1-c^2 = (2*(n:ℝ))⁻¹ := by rw [hc]; field_simp; ring
    have hGap : (2*(n:ℝ))⁻¹ ≤ b := by
      dsimp only [b,d]
      linarith only [hIndex,hdPar.2.2.2.2.1]
    apply (div_le_iff₀ (by positivity : 0 < 2*b)).2
    have H' := mul_le_mul_of_nonneg_left hGap (show 0 ≤ 2*(n:ℝ) by positivity)
    rw [mul_inv_cancel₀ (by positivity : 2*(n:ℝ) ≠ 0)] at H'
    linarith only [H']
  let X := epsilonSeam c Λ eps
  have ht : t < 0 := uEps_neg he.1
  have hX : X < 0 := vCurveEps_neg c Λ eps t hΛ hd ht
  have hσV : σ < Vend := by
    change -|t|^(1/(2*m)) < -|X|^(1/(2*m))
    rw [abs_of_neg ht,abs_of_neg hX]
    exact neg_lt_neg (Real.rpow_lt_rpow (by linarith) (neg_lt_neg src.hab) (by positivity))
  have hVend : Vend < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hX.ne) _)
  have hJ := uniqueDiffOn_Icc (hz.trans hσV)
  obtain ⟨hIn,_,hT,hPos,hRows,src₀,z₀,hz₀,hSrc₀G,hSrc₀R,hSize₀⟩ :=
    hPower 0 le_rfl uIn hu V₀ hV₀ Ωb rb φb hSb hCb eps he Ω r φ hSol hCtr hCone
  change IsDoubleNullSolution 3 Λ T O R Φ at hT
  obtain ⟨hBc,hTc,hTd⟩ := rr64b2Seam_powerGeometry hΛ he.1 hIn ha₀ ha₁
  have hPhysNeg (p : ℝ × ℝ) (hp : p ∈ B) : p.2 < 0 := hp.2.trans_lt hX
  have hPcont : ContinuousOn P B := continuousOn_fst.prodMk
    ((negativePowerChart_contDiffOn b 1).continuousOn.comp continuousOn_snd hPhysNeg)
  have hEqP (x : ℝ) (hx : x < 0) : negativePowerChart b x = firstStripPowerV c eps x := by
    change -(-x)^b = -|x|^(1/(2*m))
    have hmEq : 1/(2*m) = b := by dsimp only [m]; field_simp
    rw [hmEq,abs_of_neg hx]
  have hPs : negativePowerChart b t = σ := hEqP t ht
  have hPc (p : ℝ × ℝ) (hp : p ∈ B) : (p.2 < t ↔ (P p).2 < σ) ∧
      (t < p.2 ↔ σ < (P p).2) := by
    have hMono := (negativePowerChart_diffeomorphism hb 1).strictMonoOn
    change (p.2 < t ↔ negativePowerChart b p.2 < σ) ∧
      (t < p.2 ↔ σ < negativePowerChart b p.2)
    rw [← hPs]
    exact ⟨(hMono.lt_iff_lt (hPhysNeg p hp) ht).symm,(hMono.lt_iff_lt ht (hPhysNeg p hp)).symm⟩
  have hBL : P '' Bleft = T ∩ Prod.snd ⁻¹' Iio σ := by
    ext q
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨mem_image_of_mem P hp.1,(hPc p hp.1).1.mp hp.2⟩
    · rintro ⟨⟨p,hp,rfl⟩,hq⟩
      exact ⟨p,⟨hp,(hPc p hp).1.mpr hq⟩,rfl⟩
  have hBR : P '' Bright = T ∩ Prod.snd ⁻¹' Ioi σ := by
    ext q
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨mem_image_of_mem P hp.1,(hPc p hp.1).2.mp hp.2⟩
    · rintro ⟨⟨p,hp,rfl⟩,hq⟩
      exact ⟨p,⟨hp,(hPc p hp).2.mpr hq⟩,rfl⟩
  have hTL : P '' closure Bleft = closure (P '' Bleft) :=
    rr64b2Seam_imageClosure hBc inter_subset_left hPcont
  have hTR : P '' closure Bright = closure (P '' Bright) :=
    rr64b2Seam_imageClosure hBc inter_subset_left hPcont
  have hTclosed : IsClosed T := (hBc.image_of_continuousOn hPcont).isClosed
  have hMapL : MapsTo Prod.snd (closure (P '' Bleft)) Jleft := by
    apply closure_minimal ?_ (isClosed_Icc.preimage continuous_snd)
    rw [hBL]
    exact fun q hq => ⟨(hMap hq.1).1,hq.2.le⟩
  have hMapR : MapsTo Prod.snd (closure (P '' Bright)) Jright := by
    apply closure_minimal ?_ (isClosed_Icc.preimage continuous_snd)
    rw [hBR]
    exact fun q hq => ⟨hq.2.le,(hMap hq.1).2⟩
  have hDataL := rr64b2Seam_convexSide hTc hTd
    (isOpen_Iio.preimage continuous_snd) (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear σ)
  have hDataR := rr64b2Seam_convexSide hTc hTd
    (isOpen_Ioi.preimage continuous_snd) (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear σ)
  rw [← hBL] at hDataL
  rw [← hBR] at hDataR
  have hSubL : closure (P '' Bleft) ⊆ T := closure_minimal (image_mono inter_subset_left) hTclosed
  have hSubR : closure (P '' Bright) ⊆ T := closure_minimal (image_mono inter_subset_left) hTclosed
  obtain ⟨hZeroL,hZeroR,hJump,hδ,hδcap,hZero,hSmoothR⟩ :=
    rr64b2Seam_exactSourceAnomaly hn hΛ hc ⟨he.1,he16⟩ src hz hSrcG hCtr
      _hSrcΩ hSrcR _hSrcφ hH
  have hSmoothL : ContDiffOn ℝ 3 H Jleft := by
    apply (contDiffOn_const (c := H₀ (outgoingPowerInverse m σ))).congr
    exact fun _ hW => ite_eq_right (not_lt_of_ge hW.2)
  have chartSide {a₀ b₀ : ℝ} {S : Set (ℝ × ℝ)}
      (hza : z ≤ a₀) (hab : a₀ < b₀) (hbe : b₀ ≤ Vend)
      (hSmooth : ContDiffOn ℝ 3 H (Icc a₀ b₀))
      (hST : S ⊆ T) (hSU : UniqueDiffOn ℝ S)
      (hSMap : MapsTo Prod.snd S (Icc a₀ b₀)) :=
    rr64b2Seam_correctedSide hza hab hbe hH hSmooth hSMap
      (Model2.isDoubleNullSolution_mono hT hST hSU)
  have hCont := rr64b2Seam_groupOneContinuous (hz.trans hσV) hH hMap hT
  refine ⟨hCont.1,hCont.2.1,hCont.2.2.1,hCont.2.2.2.1,hCont.2.2.2.2.1,
    hCont.2.2.2.2.2.1,hCont.2.2.2.2.2.2,?_⟩
  intro dLOpen dROpen dLClosed dRClosed lapse₂ radius₃ scalar₃ lapseMixed δ h₂
  refine ⟨hZeroL,hZeroR,hJump,?_,?_⟩
  · intro S hS D q hq
    have applySide {a₀ b₀ : ℝ} {S : Set (ℝ × ℝ)}
        (hza : z ≤ a₀) (hab : a₀ < b₀) (hbe : b₀ ≤ Vend)
        (hSmooth : ContDiffOn ℝ 3 H (Icc a₀ b₀))
        (hST : S ⊆ T) (hSU : UniqueDiffOn ℝ S) (hSD : S ⊆ closure (interior S))
        (hSMap : MapsTo Prod.snd S (Icc a₀ b₀)) :=
      let ⟨Cside,hSolSide,hJac,hFields⟩ := chartSide hza hab hbe hSmooth hST hSU hSMap
      rr64b2Seam_groupOneReadings (LHat := LHat) Cside hST hSU hMap hH hJac hT
        (fun p hp => (hFields p hp).1) (fun p hp => (hFields p hp).2.1)
        (fun p hp => (hFields p hp).2.2.2)
        (rr64b2Seam_denseInteriorInChart hSD hSMap Cside.hg.contDiffOn.continuousOn Cside.hg.strictMonoOn)
        hSolSide (fun _ _ => rfl)
    rcases (show S = Bleft ∨ S = Bright by simpa only [mem_insert_iff,mem_singleton_iff] using hS) with rfl | rfl
    · exact applySide le_rfl hz hσV.le hSmoothL
        (subset_closure.trans hSubL) hDataL.1 hDataL.2.1 (hMapL.mono_left subset_closure) q hq
    · exact applySide hz.le hσV le_rfl hSmoothR
        (subset_closure.trans hSubR) hDataR.1 hDataR.2.1 (hMapR.mono_left subset_closure) q hq
  · intro p hp q qHat leftTrace rightTrace limitL limitR limitφ
    have hq : q ∈ T := mem_image_of_mem P hp.1
    have hqσ : q.2 = σ := by
      have hpσ : p.2 = t := hp.2
      change negativePowerChart b p.2 = σ
      rw [hpσ,hPs]
    have hLJ : q.2 ∈ Jleft := by rw [hqσ]; exact ⟨hz.le,le_rfl⟩
    have hRJ : q.2 ∈ Jright := by rw [hqσ]; exact ⟨le_rfl,hσV.le⟩
    have traceSide {a₀ b₀ : ℝ} {S : Set (ℝ × ℝ)}
        (hza : z ≤ a₀) (hab : a₀ < b₀) (hbe : b₀ ≤ Vend)
        (hSmooth : ContDiffOn ℝ 3 H (Icc a₀ b₀))
        (hST : S ⊆ T) (hSU : UniqueDiffOn ℝ S) (hSD : S ⊆ closure (interior S))
        (hSMap : MapsTo Prod.snd S (Icc a₀ b₀))
        (hqI : q.2 ∈ Icc a₀ b₀) (hzero : derivWithin H (Icc a₀ b₀) q.2 = 0) :=
      let ⟨Cside,hSolSide,hJac,hFields⟩ := chartSide hza hab hbe hSmooth hST hSU hSMap
      rr64b2Seam_correctedSideTraces Cside hST hSU hJ (Icc_subset_Icc hza hbe)
        hMap hH hSmooth hJac hT hSolSide
        (rr64b2Seam_denseInteriorInChart hSD hSMap Cside.hg.contDiffOn.continuousOn Cside.hg.strictMonoOn)
        (fun x hx => (hFields x hx).1) (fun x hx => (hFields x hx).2.1)
        (fun x hx => (hFields x hx).2.2.2) hq hqI hzero
    have hLZ : derivWithin H Jleft q.2 = 0 := hqσ ▸ hZeroL
    have hRZ : derivWithin H Jright q.2 = 0 := hqσ ▸ hZeroR
    have left := traceSide le_rfl hz hσV.le hSmoothL (subset_closure.trans hSubL)
      hDataL.1 hDataL.2.1 (hMapL.mono_left subset_closure) hLJ hLZ
    have right := traceSide hz.le hσV le_rfl hSmoothR (subset_closure.trans hSubR)
      hDataR.1 hDataR.2.1 (hMapR.mono_left subset_closure) hRJ hRZ
    have leftClosed := traceSide le_rfl hz hσV.le hSmoothL hSubL
      hDataL.2.2.1 hDataL.2.2.2 hMapL hLJ hLZ
    have rightClosed := traceSide hz.le hσV le_rfl hSmoothR hSubR
      hDataR.2.2.1 hDataR.2.2.2 hMapR hRJ hRZ
    have closedL : dLClosed = F '' closure (P '' Bleft) := by
      change (F ∘ P) '' closure Bleft = _
      exact (image_image F P (closure Bleft)).symm.trans (congrArg (fun S => F '' S) hTL)
    have closedR : dRClosed = F '' closure (P '' Bright) := by
      change (F ∘ P) '' closure Bright = _
      exact (image_image F P (closure Bright)).symm.trans (congrArg (fun S => F '' S) hTR)
    change h₂ Jright - h₂ Jleft = δ at hJump
    have openL : dLOpen = F '' (P '' Bleft) := (image_image F P Bleft).symm
    have openR : dROpen = F '' (P '' Bright) := (image_image F P Bright).symm
    have eqL : limitL Jright-limitL Jleft = -(g q)^2*δ := by
      dsimp only [limitL]
      rw [← hJump]
      ring
    have eqR : limitR Jright-limitR Jleft = -(g q)^3*δ*partialV T R q := by
      dsimp only [limitR]
      rw [← hJump]
      ring
    have eqP : limitφ Jright-limitφ Jleft = -(g q)^3*δ*Real.sqrt (R q)*partialV T Φ q := by
      dsimp only [limitφ]
      rw [← hJump]
      ring
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,eqL,eqR,eqP,?_,?_⟩
    · simpa only [leftTrace,openL,qHat,F,χ,g,LuVV,Q,j,J,lapse₂,limitL,h₂,hqσ] using left.1
    · simpa only [rightTrace,openR,qHat,F,χ,g,LuVV,Q,j,J,lapse₂,limitL,h₂,hqσ] using right.1
    · simpa only [leftTrace,openL,qHat,F,χ,g,LuVV,Q,j,J,radius₃,limitR,h₂,hqσ] using left.2.1
    · simpa only [rightTrace,openR,qHat,F,χ,g,LuVV,Q,j,J,radius₃,limitR,h₂,hqσ] using right.2.1
    · simpa only [leftTrace,openL,qHat,F,χ,g,LuVV,Q,j,J,scalar₃,limitφ,h₂,hqσ] using left.2.2.1
    · simpa only [rightTrace,openR,qHat,F,χ,g,LuVV,Q,j,J,scalar₃,limitφ,h₂,hqσ] using right.2.2.1
    · simpa only [leftTrace,openL,qHat,F,χ,g,LuVV,Q,j,J,lapseMixed,lapse₂] using left.2.2.2.1
    · simpa only [rightTrace,openR,qHat,F,χ,g,LuVV,Q,j,J,lapseMixed,lapse₂] using right.2.2.2.1
    · rw [closedL]
      simpa only [lapse₂,radius₃,scalar₃,lapseMixed,limitL,limitR,limitφ,h₂,g,qHat,F,χ,LuVV,Q,j,J,hqσ] using leftClosed.2.2.2.2
    · rw [closedR]
      simpa only [lapse₂,radius₃,scalar₃,lapseMixed,limitL,limitR,limitφ,h₂,g,qHat,F,χ,LuVV,Q,j,J,hqσ] using rightClosed.2.2.2.2
    · have hConeEq (v : ℝ) (hv : v ∈ Icc t X) : src.radiusEps (t,v) = src₀.radiusEps (t,v) :=
        let hvG : (t,v) ∈ G := hSrcG ▸ src.coneEps v hv
        (hSrcR hvG).symm.trans (hSrc₀R hvG)
      let H₀' := fun v => eps*(2-eps)*Real.log (2*partialV src₀.domain src₀.radius (t,v))
      let H' := fun W => if σ < W then H₀' (outgoingPowerInverse m W) else H₀' (outgoingPowerInverse m σ)
      have hCmp := rr64b2Seam_anomalyEqOfCone ht hX hm0 src src₀ hConeEq
      have hSmall (W : ℝ) (hW : W ∈ Jright) : |H W| ≤ Real.log 2 := by
        have hs := hSize₀ W ⟨hz₀.le.trans hW.1,hW.2⟩
        have hEq : H W = H' W := by
          have hh := hCmp hW.2
          change eps*(2-eps)*Real.log (2*partialV src.domain src.radius
              (t,outgoingPowerInverse m (if σ < W then W else σ))) =
            eps*(2-eps)*Real.log (2*partialV src₀.domain src₀.radius
              (t,outgoingPowerInverse m (if σ < W then W else σ))) at hh
          by_cases hCut : σ < W
          · simpa only [H,H',H₀,H₀',ite_eq_left hCut] using hh
          · simpa only [H,H',H₀,H₀',ite_eq_right hCut] using hh
        rw [hEq]
        exact hs
      have hCompare := (rrF1ChDef_comparability hVend.le
        (show σ ∈ Jright from ⟨le_rfl,hσV.le⟩) hSmoothR.continuousOn hSmall).1
      have hwCmp : |q.2| ≤ 2*|qHat.2| := by
        change |q.2| ≤ 2*|χ q.2|
        rw [hqσ]
        linarith
      have hUq : 0 < |q.1| := abs_pos.mpr (hp.1.1.2.1.trans_lt ht).ne
      have hUM : |q.1| ≤ M := by
        have huM : -M ≤ uIn := hu.1
        change |p.1| ≤ M
        rw [abs_of_neg (hp.1.1.2.1.trans_lt ht)]
        linarith only [huM,hp.1.1.1]
      obtain ⟨_,hRrow,hφrow,hRsize⟩ := hRows q hq
      have hRow := rr64b2Seam_weightConversion ⟨sq_nonneg d,ha₁.le⟩ hm hmN hUq hUM
        (abs_nonneg q.2) (abs_nonneg qHat.2) hwCmp hCr.le hHi.le hCφ.le hRsize hRrow hφrow
      have hAt : H σ = 0 := hZero
      have hg : g q = 1 := by
        change Real.exp (-H q.2) = 1
        rw [hqσ,hAt,neg_zero,Real.exp_zero]
      have hePos : 0 < eps := he.1
      change δ ≤ C₀*eps*|t|^(2*d^2) at hδcap
      have hCC : C₀ ≤ C := by
        dsimp only [C]
        apply le_mul_of_one_le_right hC₀.le
        have h₁ : 0 ≤ Hi*F₁ := by positivity
        have h₂' : 0 ≤ Real.sqrt A₁*Cφ*F₁ := by positivity
        linarith
      have hCR : C₀*(Hi*F₁) ≤ C := by
        dsimp only [C]
        apply mul_le_mul_of_nonneg_left _ hC₀.le
        have h : 0 ≤ Real.sqrt A₁*Cφ*F₁ := by positivity
        linarith
      have hCφ' : C₀*(Real.sqrt A₁*Cφ*F₁) ≤ C := by
        dsimp only [C]
        apply mul_le_mul_of_nonneg_left _ hC₀.le
        have h : 0 ≤ Hi*F₁ := by positivity
        linarith
      have hb₀ {K D f : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D) (hf : |f| ≤ K*D)
          (hKC : C₀*K ≤ C) : |(-δ)*f| ≤ C*eps*|t|^(2*d^2)*D := by
        rw [abs_mul,abs_neg,abs_of_nonneg hδ]
        calc
          _ ≤ (C₀*eps*|t|^(2*d^2))*(K*D) := mul_le_mul hδcap hf (abs_nonneg _) (by positivity)
          _ = (C₀*K)*(eps*|t|^(2*d^2)*D) := by ring
          _ ≤ C*(eps*|t|^(2*d^2)*D) := mul_le_mul_of_nonneg_right hKC (by positivity)
          _ = _ := by ring
      dsimp only
      rw [eqL,eqR,eqP,hg,one_pow,one_pow,neg_one_mul,abs_neg,abs_of_nonneg hδ]
      refine ⟨hδcap.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCC he.1.le) (by positivity)),?_,?_⟩
      · exact hb₀ (by positivity) (by positivity) hRow.1 hCR
      · rw [mul_assoc (-δ)]
        exact hb₀ (by positivity) (by positivity) hRow.2 hCφ'
    · intro S hS k hk D radialHat radial
      have hpOrd : p.1 < p.2 := by
        have hpSeam : p.2 = t := hp.2
        have hpLe : p.1 ≤ t := hp.1.1.2.1
        by_contra! hge
        rw [hpSeam] at hge
        have hpEq : p.1 = t := hpLe.antisymm hge
        have hBottom := hp.1.1.2.2.1
        rw [hpEq,hpSeam] at hBottom
        exact (not_le_of_gt src.hab) hBottom
      have hRq : 0 < R q := by
        change 0 < r (w (P p))
        have hwP : w (P p) = p := Prod.ext rfl (negativePowerChart_inverse hb.ne' (hPhysNeg p hp.1))
        rw [hwP]
        exact hPos p hp.1 hpOrd
      have bondiSide {a₀ b₀ : ℝ} {S : Set (ℝ × ℝ)}
          (hza : z ≤ a₀) (hab : a₀ < b₀) (hbe : b₀ ≤ Vend)
          (hSmooth : ContDiffOn ℝ 3 H (Icc a₀ b₀))
          (hST : S ⊆ T) (hSU : UniqueDiffOn ℝ S)
          (hSMap : MapsTo Prod.snd S (Icc a₀ b₀)) (hqI : q.2 ∈ Icc a₀ b₀) :=
        let ⟨Cside,_,_,hFields⟩ := chartSide hza hab hbe hSmooth hST hSU hSMap
        rr64b2Seam_localBondiTraces (ΩHat := ΩHat) (rHat := rHat) (φHat := φHat) Cside hST hSU hT hTd (fun x hx => (hRows x hx).1)
          (fun x hx => (hFields x hx).2.2.1) (fun x hx => (hFields x hx).1)
          (fun x hx => (hFields x hx).2.1) k hk hq hqI hRq
      rcases (show S = Bleft ∨ S = Bright by simpa only [mem_insert_iff,mem_singleton_iff] using hS) with rfl | rfl
      · exact bondiSide le_rfl hz hσV.le hSmoothL (subset_closure.trans hSubL)
          hDataL.1 (hMapL.mono_left subset_closure) hLJ
      · exact bondiSide hz.le hσV le_rfl hSmoothR (subset_closure.trans hSubR)
          hDataR.1 (hMapR.mono_left subset_closure) hRJ

end CriticalCollapse.FrontierW70
