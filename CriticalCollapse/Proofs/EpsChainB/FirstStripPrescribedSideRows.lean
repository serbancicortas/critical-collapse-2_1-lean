module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripCoveredAgreement
public import CriticalCollapse.Proofs.FrontierSIDES.Source
public import CriticalCollapse.Proofs.Prio9.BackgroundChart

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set B0 B0x287 DoubleNull Elem FrontierSIDES GammaCe Geom LocRi191 NCData RrChainB RrChainC Rrx294

/-- P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps
(RIIE1-CLOSE §3.1 E3). The complete landed RR-64-B2-SIDES estimates
hold on the open sides of a covered realization of the prescribed
mixed data. The corrected chart and the derivative domains remain
the ones in the side theorem. -/
theorem firstStrip_prescribedSideRows {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ M > 0, ∀ eta ∈ Ioc (0:ℝ) ((6*(n:ℝ)-1)/(160*(n:ℝ)^2)),
    ∃ U > 0, ∃ e > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      let c := b0c n
      let t := uEps eps
      let d := cEps c eps
      let a := d^2
      let m := firstStripIndex c eps
      let S := firstStrip c Λ uIn eps
      let I := regionIEps uIn t c Λ eps
      let X := epsilonSeam c Λ eps
      let K := kM uIn t X
      let a₀ := phiCenterLog d
      ∀ {Y : ℝ} {O R P : ℝ × ℝ → ℝ},
      ∀ dev : BackwardDevelopment 3 Λ (kM uIn t Y) (dataM uIn t Y) centerLine a₀ O R P,
        uIn < t → K ⊆ dev.domain → S ⊆ K →
        (∀ v ∈ Icc t X, 0 < partialV dev.domain dev.radius (t,v)) →
        (∀ v ∈ Icc t X, dev.radius (t,v) = rb (toUV n (t,v)) ∧
          dev.scalar (t,v) = (1-eps)*φb (toUV n (t,v))) →
      ∃ source : NonCollapsingSolutionData t X eps Λ,
        source.domainEps = I ∧ EqOn dev.lapse source.OmegaEpsSq I ∧
        EqOn dev.radius source.radiusEps I ∧ EqOn dev.scalar source.phiEps I ∧
        let q := 1/(2*m)
        let Q := firstStripPowerV c eps
        let E := conePowerAnomaly source m
        let F := renormalizedV E (Q X)
        let g := F ∘ Q
        let J := Icc (Q uIn) (Q X)
        let inv := Function.invFunOn F J
        let w := fun p : ℝ × ℝ => (p.1,outgoingPowerInverse m (inv p.2))
        let r := dev.radius ∘ w
        let φ := dev.scalar ∘ w
        let Ω := fun p => dev.lapse (w p)/(q*(-(w p).2)^(q-1)*Real.exp (E (inv p.2)))
        let L := fun p => Real.log (Ω p)
        let Hbg := fun v => eps*(2-eps)*Real.log
          (2*partialV (b0D uIn) (fun p => rb (toUV n p)) (t,v))
        let Ebg := fun V => if Q t < V then Hbg (outgoingPowerInverse m V)
          else Hbg (outgoingPowerInverse m (Q t))
        EqOn E Ebg (Iic (Q X)) ∧
        EqOn F (renormalizedV Ebg (Q X)) (Iic (Q X)) ∧
        (∀ p ∈ S, w (p.1,g p.2) = p) ∧
        ∀ p ∈ S, p.2 ≠ t →
          let side := S ∩ Prod.snd ⁻¹' (if p.2 < t then Iio t else Ioi t)
          let T := (fun p : ℝ × ℝ => (p.1,g p.2)) '' side
          let dU := partialU T
          let dV := partialV T
          let z := (p.1,g p.2)
          let U := |p.1|
          let W := |z.2|
          let B := |inverseEpsilonCurve c Λ eps p.2|
          |dV (dV r) z| ≤ M*(U^(2*a+3)+U^(a+2)*W^(m-1)*B^(-(1/2):ℝ)+W^(2*m-2)) ∧
          |Real.sqrt (r z)*dV (dV φ) z| ≤ M*(W^(m-2)+U^(2*a+5/2)) ∧
          |dU (dV (dV φ)) z| ≤ M*(U^(-(3/2):ℝ)*W^(m-2)+U^(2*a+1)) ∧
          |dU (dV L) z| ≤ M*(U^a+W^(m-1)*U^(-(3/2):ℝ)) ∧
          |dU (dU (dV r)) z| ≤ M*U^a ∧
          |dU (dV (dV r)) z| ≤ M*(U^(2*a+2)+U^(a+1)*W^(m-1)*B^(-(1/2):ℝ)) ∧
          |dU (dV (dV L)) z| ≤ M*(U^(2*a+1)+U^(-(3/2):ℝ)*W^(m-2)) ∧
          |dV (dV L) z| ≤ M*(U^(2*a+2)+W^(m-2)*B^(-(1/2):ℝ)) ∧
          |dV (dV (dV r)) z| ≤ M*(U^(3*a+4)+U^(a+2)*W^(m-2)*B^(-(1/2):ℝ)+W^(2*m-3)) ∧
          |Real.sqrt (r z)*dV (dV (dV φ)) z| ≤
            M*(U^(3*a+7/2)+W^(m-3)+W^(m-2)*B^(-(1/2):ℝ)*U^(a+3/2)) ∧
          |dV (dV (dV L)) z| ≤ M*(U^(3*a+3)+W^(m-2)*B^(-(1/2):ℝ)+W^(m-3)*U^(-(1/2):ℝ)) ∧
          |dV (dV (dV (dV r))) z| ≤ M*(U^(4*a+5)+U^(a+2)*W^(m-2)*B^(-(1/2):ℝ)+W^(m-3)) := by
  obtain ⟨M,hM,run⟩ := rr64b2Sides_source hn hΛ
  refine ⟨M,hM,?_⟩
  intro eta hEta
  obtain ⟨U,hU,e,he,H⟩ := run eta hEta
  refine ⟨U,hU,min e 1,lt_min he one_pos,?_⟩
  intro uIn hu V₀ hV₀ Ωb rb φb hBg hCentre eps hE c t d a m S I X K a₀ Y O R P dev
    htIn hCover hS hSlope hTrace
  have hE' : eps ∈ Ioo 0 (min e (eps1 uIn)) :=
    ⟨hE.1,hE.2.trans_le (min_le_min (min_le_left _ _) le_rfl)⟩
  obtain ⟨η,XL,Ω',r',φ',_,ref,_,hRefCover,_,hRI,_,hRefTrace,
    source,hSource,hΩ,hR,hP,hRows⟩ :=
    H uIn hu V₀ hV₀ Ωb rb φb hBg hCentre eps hE' htIn.le
  have hCone (v : ℝ) (hv : v ∈ Icc t X) : (t,v) ∈ I :=
    ⟨htIn.le,le_rfl,hv.1,hv.2⟩
  have hRIK : I ⊆ K := fun _ hp => ref.sub (hRI hp)
  have hAgreement := firstStrip_coveredDevelopments_eq hΛ htIn source.hab ref dev
    hRefCover hCover hSlope (fun v hv =>
      ⟨(hRefTrace v (hCone v hv)).1.trans (hTrace v hv).1.symm,
        (hRefTrace v (hCone v hv)).2.trans (hTrace v hv).2.symm⟩)
  have hROn : EqOn dev.radius source.radiusEps I := (hAgreement.2.1.mono hRIK).symm.trans hR
  refine ⟨source,hSource,(hAgreement.1.mono hRIK).symm.trans hΩ,
    hROn,(hAgreement.2.2.mono hRIK).symm.trans hP,?_⟩
  intro q Q E F g J inv w r φ Ω L Hbg Ebg
  have hE1 : eps < 1 := hE.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hc := (b0Par_c_sq_mem n hn).1.2
  have hd : d ≠ 0 := mul_ne_zero (sub_pos.mpr hE1).ne' (b0Par_c_pos n hn).ne'
  have ha : a < 1 := by
    change ((1-eps)*c)^2 < 1
    rw [mul_pow]
    have heSq : (1-eps)^2 ≤ 1 := by
      simpa only [one_pow] using
        (sq_le_sq₀ (sub_nonneg.mpr hE1.le) zero_le_one).mpr (by linarith [hE.1])
    exact (mul_le_of_le_one_left (sq_nonneg c) heSq).trans_lt hc
  have hm : 0 < m := div_pos one_pos (mul_pos (by norm_num) (sub_pos.mpr ha))
  have ht := uEps_neg hE.1
  have hX : X < 0 := vCurveEps_neg c Λ eps t hΛ hd ht
  have hQ : StrictMonoOn Q (Iio 0) := negativePowerLabel_strictMono hm
  have hFM : StrictMonoOn F J :=
    (rr64b2Sides_coneChartOrder source hX hm (hQ.monotoneOn hu.2 ht htIn.le)).2.2
  have hInv (p : ℝ × ℝ) (hp : p ∈ S) : w (p.1,g p.2) = p := by
    have hpK := hS hp
    have hpNeg := hpK.2.2.2.trans_lt hX
    have hJ : Q p.2 ∈ J :=
      ⟨hQ.monotoneOn hu.2 hpNeg (hpK.1.trans hpK.2.2.1),
        hQ.monotoneOn hpNeg hX hpK.2.2.2⟩
    refine Prod.ext ?_ ?_
    · rfl
    change outgoingPowerInverse m (inv (F (Q p.2))) = p.2
    rw [show inv (F (Q p.2)) = Q p.2 from hFM.injOn.leftInvOn_invFunOn hJ]
    exact rrF1ChDef_powerInverse_left hm hpNeg
  have hConeBg (v : ℝ) (hv : v ∈ Icc t X) : (t,v) ∈ b0D uIn :=
    ⟨htIn.le,hv.1,hv.2.trans_lt hX⟩
  have hPhysical := (Prio9.bn06_backgroundChart hn hu.2 hV₀ hBg).1
  have hConeEqual (v : ℝ) (hv : v ∈ Icc t X) :
      source.radius (t,v) = rb (toUV n (t,v)) :=
    (source.radius_data v hv).symm.trans ((hROn (hCone v hv)).symm.trans (hTrace v hv).1)
  have hSlopeEqual (v : ℝ) (hv : v ∈ Icc t X) :
      partialV source.domain source.radius (t,v) =
        partialV (b0D uIn) (fun p => rb (toUV n p)) (t,v) := by
    have hs := trace_hasDerivWithinAt source.cone
      (source.solution.2.2.2.1.differentiableOn (by norm_num) _ (source.cone v hv))
    have hb := trace_hasDerivWithinAt hConeBg
      (hPhysical.2.2.2.1.differentiableOn (by norm_num) _ (hConeBg v hv))
    exact (uniqueDiffOn_Icc source.hab v hv).eq_deriv _ hs
      (hb.congr_of_mem hConeEqual hv)
  have hAnomaly : EqOn E Ebg (Iic (Q X)) := by
    intro V hV
    change (if Q t < V then
      eps*(2-eps)*Real.log (2*partialV source.domain source.radius (t,outgoingPowerInverse m V))
      else eps*(2-eps)*Real.log
        (2*partialV source.domain source.radius (t,outgoingPowerInverse m (Q t)))) = Ebg V
    have htQ := show Q t < 0 from neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) _)
    have hXQ := show Q X < 0 from neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hX.ne) _)
    have hvt : outgoingPowerInverse m (Q t) = t := rrF1ChDef_powerInverse_left hm ht
    have hvX : outgoingPowerInverse m (Q X) = X := rrF1ChDef_powerInverse_left hm hX
    dsimp only [Ebg,Hbg]
    by_cases h : Q t < V
    · have hVneg : V < 0 := hV.trans_lt hXQ
      have hinv := (rrF1ChDef_powerInverseGeometry hm).2.monotoneOn
      have hI : outgoingPowerInverse m V ∈ Icc t X :=
        ⟨hvt ▸ hinv htQ hVneg h.le,hvX ▸ hinv hVneg hXQ hV⟩
      rw [ite_eq_left h,ite_eq_left h,hSlopeEqual _ hI]
    · rw [ite_eq_right h,ite_eq_right h,hvt,hSlopeEqual t ⟨le_rfl,source.hab.le⟩]
  have hChart : EqOn F (renormalizedV Ebg (Q X)) (Iic (Q X)) := by
    intro V hV
    change renormalizedV E (Q X) V = renormalizedV Ebg (Q X) V
    unfold renormalizedV
    congr 1
    apply intervalIntegral.integral_congr
    intro W hW
    rw [uIcc_of_ge (show V ≤ Q X from hV)] at hW
    exact congrArg Real.exp (hAnomaly hW.2)
  refine ⟨hAnomaly,hChart,hInv,?_⟩
  intro p hp hpt side T dU dV z Uabs W B
  let chart := fun p : ℝ × ℝ => (p.1,g p.2)
  have hz : z ∈ T := mem_image_of_mem chart ⟨hp,by
    rcases lt_or_gt_of_ne hpt with h | h
    · simpa only [mem_preimage,ite_eq_left h,mem_Iio] using h
    · simpa only [mem_preimage,ite_eq_right (not_lt_of_ge h.le),mem_Ioi] using h⟩
  have hw : MapsTo w T K := by
    rintro _ ⟨p',hp',rfl⟩
    change w (p'.1,g p'.2) ∈ K
    rw [hInv p' hp'.1]
    exact hS hp'.1
  have rEq : EqOn r (ref.radius ∘ w) T :=
    fun p' hp' => (hAgreement.2.1 (hw hp')).symm
  have φEq : EqOn φ (ref.scalar ∘ w) T :=
    fun p' hp' => (hAgreement.2.2 (hw hp')).symm
  have LEq : EqOn L (fun p' => Real.log
      (ref.lapse (w p')/(q*(-(w p').2)^(q-1)*Real.exp (E (inv p'.2))))) T := by
    intro p' hp'
    dsimp only [L,Ω]
    rw [hAgreement.1 (hw hp')]
  have vEq {f g : ℝ × ℝ → ℝ} (h : EqOn f g T) : EqOn (dV f) (dV g) T :=
    fun _ hp' => Calc.partialV_congr h hp'
  have uEq {f g : ℝ × ℝ → ℝ} (h : EqOn f g T) : EqOn (dU f) (dU g) T :=
    fun _ hp' => Calc.partialU_congr h hp'
  rw [rEq hz, vEq (vEq rEq) hz, vEq (vEq (vEq rEq)) hz, vEq (vEq (vEq (vEq rEq))) hz,
    vEq (vEq φEq) hz,vEq (vEq (vEq φEq)) hz,uEq (vEq (vEq φEq)) hz,
    uEq (uEq (vEq rEq)) hz,uEq (vEq (vEq rEq)) hz,
    vEq (vEq LEq) hz,uEq (vEq LEq) hz,uEq (vEq (vEq LEq)) hz,vEq (vEq (vEq LEq)) hz]
  exact hRows p hp hpt

end CriticalCollapse.EpsChainB
