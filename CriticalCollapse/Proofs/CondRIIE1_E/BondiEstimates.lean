module

public import CriticalCollapse.Proofs.CondRIIE1_E.HigherChart

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter MeasureTheory Geom NCData Elem EpsChainB Gcc258 LocRi191 B0 B0x287
  RrChainC RrChainD DoubleNull GammaCe Prio12 Rrx294 Ri211 RrChainB GarfEight
open FrontierSIDES FrontierW74 BondiConv2 Gt36
open scoped Topology

set_option autoImplicit false

namespace FirstStrip

noncomputable def reduceBondiEstimates : FirstStrip.TwoCases (splitStripEstimates.second) := by
  refine ⟨?_, ?_, ?_⟩
  case refine_3 =>
    intro leftCase rightCase
    intro_strip_case
    intro Dr bar lapse
    have hSize {q : ℝ × ℝ} (hq : q ∈ T) : 0 < |q.1| ∧ |q.1| ≤ UR := by
      obtain ⟨p,hp,rfl⟩ := hq
      have hp0 := hp.1.2.1.trans_lt ht
      refine ⟨abs_pos.mpr hp0.ne,?_⟩
      change |p.1| ≤ UR
      rw [abs_of_neg hp0]
      exact neg_le.mp (huR.1.trans hp.1.1)
    have hRV (q : ℝ × ℝ) (hq : q ∈ T) : 0 < partialV T R q := by
      have h := (hMetric q hq).2.1.1
      exact (mul_pos hlo (add_pos_of_pos_of_nonneg
        (Real.rpow_pos_of_pos (hSize hq).1 _) (by positivity))).trans_le h
    have hRadSize (q : ℝ × ℝ) (hq : q ∈ T) :
        |q.1|/4 ≤ R q ∧ R q ≤ |q.1| ∧ |partialU T R q| ≤ 1 := by
      obtain ⟨p,hp,rfl⟩ := hq
      have hq : F p ∈ T := mem_image_of_mem F hp
      have hR : R (F p) = r p := (hRadius p hp).1
      have hU : partialU T R (F p) = partialU D r p := (hRadius p hp).2
      rw [hR,hU]
      exact hRadiusSize (hSize hq).1 (hSize hq).2 (by positivity)
        (hEnergy p hp).2.2.2.2.1 (hEnergy p hp).2.2.2.2.2
    have hRPos (q : ℝ × ℝ) (hq : q ∈ T) : 0 < R q :=
      (div_pos (hSize hq).1 (by norm_num)).trans_le (hRadSize q hq).1
    have hBasic (q : ℝ × ℝ) (hq : q ∈ T) :
        |bar q| ≤ 2 ∧ |partialU T scalar q| ≤ (C+1)*|q.1|^(-1:ℝ) := by
      have ⟨hu0,huR⟩ := hSize hq
      have hu1 := huR.trans hUR₁
      refine ⟨?_,?_⟩
      · change |-2 * partialU T R q| ≤ _
        rw [abs_mul,show |(-2:ℝ)| = 2 by norm_num]
        exact (mul_le_mul_of_nonneg_left (hRadSize q hq).2.2 (by norm_num)).trans_eq (mul_one _)
      · have h := (hFirst q hq).1
        have hd₁ : |d| ≤ 1 := by nlinarith only [ha1,abs_nonneg d,sq_abs d]
        have hβ : 0 ≤ 2-a*(a+1) := by
          nlinarith only [mul_pos (sub_pos.mpr ha1) (show 0 < a+2 by linarith only [ha0])]
        have hPow : |q.1|^(1-a*(a+1)) ≤ |q.1|^(-1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith only [hβ])
        have hDiv : abs (d / |q.1|) ≤ |q.1|^(-1:ℝ) := by
          rw [abs_div,abs_abs,Real.rpow_neg_one]
          exact (div_le_div_of_nonneg_right hd₁ hu0.le).trans_eq (one_div _)
        calc
          |partialU T scalar q| ≤ abs (partialU T scalar q-d/|q.1|)+abs (d/|q.1|) := by
            conv_lhs => rw [show partialU T scalar q = (partialU T scalar q-d/|q.1|)+d/|q.1| by ring]
            exact abs_add_le _ _
          _ ≤ C*|q.1|^(-1:ℝ)+|q.1|^(-1:ℝ) :=
            add_le_add (h.trans (mul_le_mul_of_nonneg_left hPow hC.le)) hDiv
          _ = _ := by ring
    refine ⟨?_,?_,?_⟩
    · intro q hq
      obtain ⟨hbar,hscalar⟩ := hBasic q hq
      exact ⟨hRV q hq,hbar.trans hTwo,riiE1E_scale hscalar hC₂' (by positivity)⟩
    · intro f hf j hj
      obtain ⟨hG,hB,hP,hN⟩ := rr64b2Seam_bondiPhysicalContinuity hSolT hDense hRPos hRV j hj
      simp only [mem_insert_iff,mem_singleton_iff] at hf
      rcases hf with rfl|rfl|rfl|rfl
      all_goals assumption

    · have hseamLt : seam < Vend := by
        change firstStripPowerV c eps t < firstStripPowerV c eps X
        rw [riiE1E_powerLabel ha1 ht,riiE1E_powerLabel ha1 hX]
        exact (negativePowerChart_diffeomorphism (sub_pos.mpr ha1) 1).strictMonoOn ht hX htX
      have hχ := (rrF1ChDef_diffeomorphism (hz.trans hseamLt) 1 hH).strictMonoOn
      have hχC := (rrF1ChDef_Ck (hz.trans hseamLt) 1 hH).continuousOn
      have hSneg : MapsTo Prod.snd S (Iio (0:ℝ)) := fun p hp => hp.2.trans_lt hX
      have hFmono := (negativePowerChart_diffeomorphism (sub_pos.mpr ha1) 1).strictMonoOn
      have hσ : negativePowerChart b t = seam := (riiE1E_powerLabel ha1 ht).symm
      have hσJ : seam ∈ J := ⟨hz.le,hseamLt.le⟩
      have hInv (q : ℝ × ℝ) (hq : q ∈ T) : wHat (Fhat q) = q :=
        Prod.ext rfl (hχ.injOn.leftInvOn_invFunOn (hMap hq))
      have hLabels (q : ℝ × ℝ) (hq : q ∈ T) :
          0 < |(Fhat q).2| ∧ |(Fhat q).2| ≤ 1 ∧ 0 < |uC q.2| ∧
          |(Fhat q).2|^(m-2)*|uC q.2|^(-(1/2):ℝ) ≤ KW*|(Fhat q).2|^(1/2:ℝ) := by
        obtain ⟨p,hp,rfl⟩ := hq
        have hh := hChartWeights eps hεW uIn huW hH.continuousOn
          (fun v hv => (hHBounds v hv).1) p hp (hMap (mem_image_of_mem F hp))
        exact ⟨hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2.2.2.2⟩
      have hSmoothL : ContDiffOn ℝ 3 H (Icc z seam) :=
        rr64b2Sides_coneAnomalyOnFibre source hX hm₀
          hseamLt.le (Or.inl le_rfl)
      have hSmoothR : ContDiffOn ℝ 3 H (Icc seam Vend) :=
        rr64b2Sides_coneAnomalyOnFibre source hX hm₀
          le_rfl (Or.inr le_rfl)
      have hCov := (hS1 n Λ hn hΛ uIn huCH V0 hV0 Ωb rb φb hBg hBgCenter eps hεCH
        Ω r φ source hDom hDomEps hΩ hr hφ hSolU hSolS hCentre hData z hz hH hMap).2
      let W := fun q : ℝ × ℝ => |(Fhat q).2|
      let E := fun q => W q^(1/2:ℝ)
      have hScalarOff (q : ℝ × ℝ) (hq : q ∈ T) (hqs : q.2 ≠ seam) :
          |Dr scalar q| ≤ M*(|q.1|^(-1:ℝ)+E q*|q.1|^(-4:ℝ)) ∧
          |Dr (Dr scalar) q| ≤ M*(|q.1|^(-2:ℝ)+E q*|q.1|^(-10:ℝ)) ∧
          |Dr (Dr (Dr scalar)) q| ≤ M*(|q.1|^(-3:ℝ)+E q*|q.1|^(-16:ℝ)) ∧
          |Dr scalar q| ≤ M*|q.1|^(-3:ℝ) ∧ |Dr (Dr scalar) q| ≤ M*|q.1|^(-9:ℝ) := by
        generalize_strip_case leftCase after rightCase
      generalize_strip_case rightCase after rightCase

theorem scalarOffSeam : reduceBondiEstimates.first := by
  intro_strip_case
  obtain ⟨p,hp,rfl⟩ := hq
  have hq : F p ∈ T := mem_image_of_mem F hp
  have hps : p.2 ≠ t := fun h => hqs ((congrArg (negativePowerChart b) h).trans hσ)
  let side : Bool := decide (t < p.2)
  let G := if side then S ∩ Prod.snd ⁻¹' Ioi t else S ∩ Prod.snd ⁻¹' Iio t
  let Gc := if side then S ∩ Prod.snd ⁻¹' Ici t else S ∩ Prod.snd ⁻¹' Iic t
  let Aopen := F '' G
  let Aclosed := F '' Gc
  let Eopen := Fhat '' Aopen
  let Eclosed := Fhat '' Aclosed
  have hGc : Gc ∈ ({S ∩ Prod.snd ⁻¹' Iic t,S ∩ Prod.snd ⁻¹' Ici t} :
      Set (Set (ℝ × ℝ))) := by
    by_cases hh : t < p.2 <;> simp [Gc,side,hh]
  have hGSub : G ⊆ Gc := by
    by_cases hh : t < p.2
    · simpa [G,Gc,side,hh] using
        (inter_subset_inter_right S (preimage_mono (f := Prod.snd) Ioi_subset_Ici_self :
          Prod.snd ⁻¹' Ioi t ⊆ Prod.snd ⁻¹' Ici t))
    · simpa [G,Gc,side,hh] using
        (inter_subset_inter_right S (preimage_mono (f := Prod.snd) Iio_subset_Iic_self :
          Prod.snd ⁻¹' Iio t ⊆ Prod.snd ⁻¹' Iic t))
  have hGcSub : Gc ⊆ S := by
    dsimp only [Gc]
    split <;> exact inter_subset_left
  have hpG : p ∈ G := by
    rcases hps.lt_or_gt with h | h
    · simpa [G,side,h.not_gt] using (show p ∈ S ∩ Prod.snd ⁻¹' Iio t from ⟨hp,h⟩)
    · simpa [G,side,h] using (show p ∈ S ∩ Prod.snd ⁻¹' Ioi t from ⟨hp,h⟩)
  have hpGc := hGSub hpG
  have hpA : F p ∈ Aopen := mem_image_of_mem F hpG
  have hpAc : F p ∈ Aclosed := mem_image_of_mem F hpGc
  have hpE : Fhat (F p) ∈ Eopen := mem_image_of_mem Fhat hpA
  have hClosure : closure G = Gc := by
    by_cases hh : t < p.2
    · simpa [G,Gc,side,hh] using hGeoRight
    · have hpLeft := hps.lt_of_le (le_of_not_gt hh)
      have hlow : vCurveEps c Λ eps uIn < t :=
        ((rr64bW_curveStrictMono hΛ hd).monotoneOn (hut.trans ht).le
          (hp.1.2.1.trans ht.le) hp.1.1).trans_lt (hp.1.2.2.1.trans_lt hpLeft)
      simpa [G,Gc,side,hh] using hGeoLeft hlow
  have hSideSet : (Aopen = T ∩ Prod.snd ⁻¹' Iio seam ∨
      Aopen = T ∩ Prod.snd ⁻¹' Ioi seam) := by
    have hLT (x : ℝ × ℝ) (hx : x ∈ S) :
        (F x).2 < seam ↔ x.2 < t := by
      rw [← hσ]
      exact hFmono.lt_iff_lt (hSneg hx) ht
    have hGT (x : ℝ × ℝ) (hx : x ∈ S) :
        seam < (F x).2 ↔ t < x.2 := by
      rw [← hσ]
      exact hFmono.lt_iff_lt ht (hSneg hx)
    by_cases hh : t < p.2
    · right
      ext x
      change x ∈ F '' G ↔ _
      simp only [G,side,hh,decide_true,ite_true]
      exact ⟨by rintro ⟨q,hq,rfl⟩; exact ⟨mem_image_of_mem F hq.1,(hGT q hq.1).2 hq.2⟩,
        by rintro ⟨⟨q,hq,rfl⟩,hq'⟩; exact ⟨q,⟨hq,(hGT q hq).1 hq'⟩,rfl⟩⟩
    · left
      ext x
      change x ∈ F '' G ↔ _
      simp only [G,side,hh,decide_false]
      exact ⟨by rintro ⟨q,hq,rfl⟩; exact ⟨mem_image_of_mem F hq.1,(hLT q hq.1).2 hq.2⟩,
        by rintro ⟨⟨q,hq,rfl⟩,hq'⟩; exact ⟨q,⟨hq,(hLT q hq).1 hq'⟩,rfl⟩⟩
  have hTGerm : T =ᶠ[𝓝 (F p)] Aclosed := by
    rcases hSideSet with h | h
    · exact riiE1E_openGerm (h ▸ image_mono hGSub) (image_mono hGcSub)
        (isOpen_Iio.preimage continuous_snd) (show F p ∈ Prod.snd ⁻¹' Iio seam from (h ▸ hpA).2)
    · exact riiE1E_openGerm (h ▸ image_mono hGSub) (image_mono hGcSub)
        (isOpen_Ioi.preimage continuous_snd) (show F p ∈ Prod.snd ⁻¹' Ioi seam from (h ▸ hpA).2)
  obtain ⟨O,_,hO,hEqO,hPart⟩ :=
    rr64b2Sides_correctedOpenRestriction hMap hσJ hχ hSideSet
  change Eopen = That ∩ O at hEqO
  have hEU : UniqueDiffOn ℝ Eopen := by
    rw [hEqO]
    exact hUniqueHat.inter hO
  have hEGerm : Eopen =ᶠ[𝓝 (Fhat (F p))] Eclosed := by
    have hpg : Fhat (F p) ∈ O := by
      have hp' := hpE
      rw [hEqO] at hp'
      exact hp'.2
    have hSmall : That ∩ O ⊆ Eopen := by rw [hEqO]
    have hBig : Eclosed ⊆ That := image_mono (image_mono hGcSub)
    have hEC : Eopen ⊆ Eclosed := image_mono (image_mono hGSub)
    exact (riiE1E_openGerm hSmall (hEC.trans hBig) hO hpg).symm.trans
      (riiE1E_openGerm (hSmall.trans hEC) hBig hO hpg)
  have hReg : ContDiffOn ℝ 4 rHat Eopen ∧ ContDiffOn ℝ 3 φHat Eopen := by
    have hAT : Aopen ⊆ T := image_mono (hGSub.trans hGcSub)
    by_cases hh : t < p.2
    · apply riiE1E_correctedSideRegularity hH.continuousOn hseamLt
        (Icc_subset_Icc hz.le le_rfl) hSmoothR ?_
        (hSolT.2.2.2.1.mono hAT) (hSolT.2.2.2.2.1.mono hAT)
      rintro _ ⟨x,hx,rfl⟩
      have hxG : x ∈ S ∩ Prod.snd ⁻¹' Ioi t := by simpa [G,side,hh] using hx
      have hLo : seam ≤ (F x).2 := hσ ▸
        (hFmono ht (hSneg hxG.1) hxG.2).le
      exact ⟨hLo,(hMap (hAT (mem_image_of_mem F hx))).2⟩
    · apply riiE1E_correctedSideRegularity hH.continuousOn hz
        (Icc_subset_Icc le_rfl hseamLt.le) hSmoothL ?_
        (hSolT.2.2.2.1.mono hAT) (hSolT.2.2.2.2.1.mono hAT)
      rintro _ ⟨x,hx,rfl⟩
      have hxG : x ∈ S ∩ Prod.snd ⁻¹' Iio t := by simpa [G,side,hh] using hx
      have hHi : (F x).2 ≤ seam := hσ ▸
        (hFmono (hSneg hxG.1) ht hxG.2).le
      exact ⟨(hMap (hAT (mem_image_of_mem F hx))).1,hHi⟩
  have hκlo : κ ≤ lo' := min_le_right _ _
  have hν (x : ℝ × ℝ) (hx : x ∈ Eopen) : 0 < partialV Eopen rHat x := by
    have heq := (hPart rHat x hx).2.1
    obtain ⟨y,hy,rfl⟩ := hx
    have hyT := image_mono (hGSub.trans hGcSub) hy
    rw [heq]
    exact (mul_pos hlo'
      (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (hSize hyT).1 _) (by positivity))).trans_le
      (hCorrected y hyT).2.2.2.2.2.1.1
  have hCov' (j : ℕ) (hj : j ≤ 3) :
      ((radialOperator Aclosed R)^[j]) scalar (F p) =
      ((radialOperator Eclosed rHat)^[j]) φHat (Fhat (F p)) :=
    (hCov Gc hGc (F p) hpAc j hj).1
  obtain ⟨hW,hW₁,hUC,hBound⟩ := hLabels (F p) hq
  have hCa : C₂ ≤ Cs := le_max_right _ _
  have hCb : B' ≤ Cs := le_max_left _ _
  have hRadVal : rHat (Fhat (F p)) = R (F p) := congrArg R (hInv (F p) hq)
  have hrad : κ*|(F p).1| ≤ rHat (Fhat (F p)) := by
    rw [hRadVal]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans
      (by simpa [div_eq_mul_inv,mul_comm] using (hRadSize _ hq).1)
  have hr₂ := (hOpen side (F p) hpA).1
  have hφ₂ := (hOpen side (F p) hpA).2.1
  let GC := if side then closure (S ∩ Prod.snd ⁻¹' Ioi t)
    else closure (S ∩ Prod.snd ⁻¹' Iio t)
  have hGC : GC = Gc := by
    rw [← hClosure]
    dsimp only [GC,G]
    split <;> rfl
  have hpBc : F p ∈ F '' GC := by rwa [hGC]
  have hClosed' := hClosed side (F p) hpBc
  let DC := Fhat '' (F '' GC)
  have hDC : DC = Eclosed := congrArg (fun D' => Fhat '' (F '' D')) hGC
  have hR3 := hClosed'.2.1
  change |((partialV DC)^[3]) rHat (Fhat (F p))| ≤
    C₂*(|(F p).1|^(3*a+4)+|(F p).1|^(a+2)*W (F p)^(m-2)*|uC (F p).2|^(-(1/2):ℝ)+
      W (F p)^(2*m-3)) at hR3
  have hP3 := hClosed'.2.2.1
  change |Real.sqrt (rHat (Fhat (F p))) * ((partialV DC)^[3]) φHat (Fhat (F p))| ≤
    C₂*(|(F p).1|^(3*a+7/2)+W (F p)^(m-3)+
      W (F p)^(m-2)*|uC (F p).2|^(-(1/2):ℝ)*|(F p).1|^(a+3/2)) at hP3
  rw [hDC] at hR3 hP3
  rw [← riiE1E_iterateVGerm hEGerm hpE rHat 3] at hR3
  rw [← riiE1E_iterateVGerm hEGerm hpE φHat 3] at hP3
  refine hScalarTransfer (D := T) (E := Eopen) (A := Aclosed) (B := Eclosed)
    (R := R) (P := scalar) (rHat := rHat) (pHat := φHat) hq hpE hTGerm hEGerm hCov' hEU
    (hReg.1.of_le (by norm_num)) hReg.2 hν
    (hSize hq).1 ((hSize hq).2.trans hUR₁) hW hW₁ hUC
    (by positivity) ha1.le hm hBound hrad ?_ ?_ ?_ ?_ ?_ ?_
  · rw [(hPart rHat _ hpE).2.1]
    apply le_trans _ (hCorrected (F p) hq).2.2.2.2.2.1.1
    exact mul_le_mul_of_nonneg_right hκlo (by positivity)
  · rw [(hPart φHat _ hpE).2.1]
    exact riiE1E_scale (hCorrected (F p) hq).2.2.2.2.2.2.2.2.1 hCb (by positivity)
  · rw [hr₂]
    exact riiE1E_scale (hC23 (F p) hq).1 hCa (by positivity)
  · exact riiE1E_scale hR3 hCa (by positivity)
  · rw [hφ₂]
    exact riiE1E_scale (hC23 (F p) hq).2.1 hCa (by positivity)
  · exact riiE1E_scale hP3 hCa (by positivity)

theorem transportOnStrip : reduceBondiEstimates.second := by
  intro_strip_case
  have hJets := rr64b2Seam_bondiPhysicalContinuity hSolT hDense hRPos hRV
  have hECont : ContinuousOn E T :=
    (hχC.comp continuousOn_snd hMap).abs.rpow_const (fun _ _ => Or.inr (by norm_num))
  have hUCont (e : ℝ) : ContinuousOn (fun q : ℝ × ℝ => |q.1|^e) T :=
    continuousOn_fst.abs.rpow_const (fun q hq => Or.inl (hSize hq).1.ne')
  have hExtScalar (j : ℕ) (hj : j ≤ 3) (k l : ℝ)
      (h : ∀ q ∈ T, q.2 ≠ seam → |((Dr^[j]) scalar) q| ≤ M*(|q.1|^k+E q*|q.1|^l)) :
      ∀ q ∈ T, |((Dr^[j]) scalar) q| ≤ M*(|q.1|^k+E q*|q.1|^l) :=
    riiE1E_extendOffSeam hDense (hJets j hj).2.2.1.abs
      (((hUCont k).add (hECont.mul (hUCont l))).const_mul M) h
  have hCrude (j : ℕ) (hj : j ≤ 3) (k : ℝ)
      (h : ∀ q ∈ T, q.2 ≠ seam → |((Dr^[j]) scalar) q| ≤ M*|q.1|^k) :
      ∀ q ∈ T, |((Dr^[j]) scalar) q| ≤ M*|q.1|^k :=
    riiE1E_extendOffSeam hDense (hJets j hj).2.2.1.abs ((hUCont k).const_mul M) h
  have hScalar₁ := hExtScalar 1 (by decide) (-1) (-4) (fun q hq hs => (hScalarOff q hq hs).1)
  have hScalar₂ := hExtScalar 2 (by decide) (-2) (-10) (fun q hq hs => (hScalarOff q hq hs).2.1)
  have hScalar₃ := hExtScalar 3 (by decide) (-3) (-16) (fun q hq hs => (hScalarOff q hq hs).2.2.1)
  have hCrude₁ := hCrude 1 (by decide) (-3) (fun q hq hs => (hScalarOff q hq hs).2.2.2.1)
  have hCrude₂ := hCrude 2 (by decide) (-9) (fun q hq hs => (hScalarOff q hq hs).2.2.2.2)
  have hWeightedScalar (q : ℝ × ℝ) (hq : q ∈ T) (j : ℕ) (hj : 1 ≤ j) (hj₃ : j ≤ 3) :
      |((Dr^[j]) scalar) q| ≤ M*(|q.1|^(-(j:ℝ))+E q*|q.1|^(-20:ℝ)) := by
    have hPow (k : ℝ) (hk : -20 ≤ k) : |q.1|^k ≤ |q.1|^(-20:ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (hSize hq).1 ((hSize hq).2.trans hUR₁) hk
    have stretch (k l : ℝ) (hl : -20 ≤ l) :
        M*(|q.1|^k+E q*|q.1|^l) ≤ M*(|q.1|^k+E q*|q.1|^(-20:ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right
        (mul_le_mul_of_nonneg_left (hPow l hl) (by dsimp [E]; positivity)) _) hM.le
    have hCases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hCases with rfl | rfl | rfl
    · simpa only [Nat.cast_one] using (hScalar₁ q hq).trans (stretch (-1) (-4) (by norm_num))
    · simpa only [Nat.cast_ofNat] using
        (hScalar₂ q hq).trans (stretch (-2) (-10) (by norm_num))
    · simpa only [Nat.cast_ofNat] using
        (hScalar₃ q hq).trans (stretch (-3) (-16) (by norm_num))
  have hOther (q : ℝ × ℝ) (hq : q ∈ T) (hj : q.1 < t) :
      ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      |((Dr^[j]) lapse) q| ≤ CB*(|q.1|^(-2-(j:ℝ))+E q*|q.1|^(-20:ℝ)) ∧
      |((Dr^[j]) bar) q| ≤ CB*(|q.1|^(-(j:ℝ))+E q*|q.1|^(-20:ℝ)) ∧
      |((Dr^[j]) (partialU T scalar)) q| ≤ CB*(|q.1|^(-1-(j:ℝ))+E q*|q.1|^(-20:ℝ)) := by
    have huq : uIn ≤ q.1 := by obtain ⟨p,hp,rfl⟩ := hq; exact hp.1.1
    obtain ⟨hEnds,hSlice⟩ := riiE1E_powerSliceAt hΛ hε.1 ⟨huq,hj⟩ hd ha1
    have hv : q.2 ∈ Icc (negativePowerChart b (vCurveEps c Λ eps q.1))
        (negativePowerChart b (epsilonSeam c Λ eps)) := by
      rw [← hSlice]
      change (q.1,q.2) ∈ T
      simpa only [Prod.mk.eta] using hq
    have hUq := (hSize hq).1
    have hEq₁ : 0 ≤ E q := by dsimp [E]; positivity
    have hEq₂ : E q ≤ 1 := Real.rpow_le_one (hLabels q hq).1.le
      (hLabels q hq).2.1 (by norm_num)
    have hR := hRadSize q hq
    have hInvR : (2*(R q/|q.1|))⁻¹ ≤ A := by
      apply le_trans _ hAle2
      have hQuarter : (1/4:ℝ) ≤ R q/|q.1| := (le_div_iff₀ hUq).2
        (by simpa [div_eq_mul_inv,mul_comm] using hR.1)
      exact (inv_le_comm₀ (by positivity) (by positivity)).2 (by linarith only [hQuarter])
    have hLapse : |lapse q| ≤ A*|q.1|^(-2:ℝ) := by
      have hL : 0 < lapse q := div_pos (hSolT.2.2.2.2.2.1 q hq) (hRV q hq)
      rw [abs_of_pos hL]
      have hRaw := (hMetric q hq).1.2
      apply hRaw.trans
      apply mul_le_mul hAlehi _ (by positivity) (hM.le.trans hAleM)
      rw [Real.rpow_neg hUq.le (2:ℝ)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hUq (2:ℝ)) (le_add_of_nonneg_left (by positivity))
    have hRupper : R q ≤ A*|q.1| := by
      refine hR.2.1.trans ?_
      have hA₁ : 1 ≤ A := (by norm_num : (1:ℝ) ≤ 2).trans hAle2
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hA₁ (abs_nonneg q.1)
    have hRows := hTransport (D := T) (Ω := L) (r := R) (φ := scalar) (E := E q)
      hΛ.le hAleL hSolT hDense hRPos hRV hEnds hSlice hv hUq
      ((hSize hq).2.trans hUR₁) hEq₁ hEq₂ hRupper hInvR hLapse ((hBasic q hq).1.trans hAle2)
      (riiE1E_scale (hBasic q hq).2 hAleC (by positivity))
      (riiE1E_scale (hCrude₁ q hq) hAleM (by positivity))
      (riiE1E_scale (hCrude₂ q hq) hAleM (by positivity))
      (riiE1E_scale (hScalar₁ q hq) hAleM (by positivity))
      (riiE1E_scale (hScalar₂ q hq) hAleM (by positivity))
      (riiE1E_scale (hScalar₃ q hq) hAleM (by positivity))
    simpa only [Prod.mk.eta] using hRows
  have hExtTip {f g : ℝ × ℝ → ℝ}
      (hf : ContinuousOn f T) (hg : ContinuousOn g T)
      (h : ∀ q ∈ T, q.1 < t → f q ≤ g q) : ∀ q ∈ T, f q ≤ g q := by
    intro q hq
    have hIn (x : ℝ × ℝ) (hx : x ∈ T) : x.1 ≤ t := by
      obtain ⟨p,hp,rfl⟩ := hx
      exact hp.1.2.1
    have hStrict (x : ℝ × ℝ) (hx : x ∈ interior T) : x.1 < t := by
      have hOpen := isOpenMap_fst (interior T) isOpen_interior
      have hx' : x.1 ∈ Prod.fst '' interior T := mem_image_of_mem _ hx
      have hSub : Prod.fst '' interior T ⊆ Iic t := by
        rintro _ ⟨y,hy,rfl⟩
        exact hIn y (interior_subset hy)
      have hx'' := interior_maximal hSub hOpen hx'
      rwa [interior_Iic] at hx''
    exact ContinuousWithinAt.closure_le (hDense hq)
      ((hf q hq).mono interior_subset) ((hg q hq).mono interior_subset)
      (fun x hx => h x (interior_subset hx) (hStrict x hx))
  have hQuant (q : ℝ × ℝ) (hq : q ∈ T) (j : ℕ) (hj : 1 ≤ j) (hj₃ : j ≤ 3) :
      |((Dr^[j]) lapse) q| ≤ CB*(|q.1|^(-2-(j:ℝ))+E q*|q.1|^(-20:ℝ)) ∧
      |((Dr^[j]) bar) q| ≤ CB*(|q.1|^(-(j:ℝ))+E q*|q.1|^(-20:ℝ)) ∧
      |((Dr^[j]) (partialU T scalar)) q| ≤ CB*(|q.1|^(-1-(j:ℝ))+E q*|q.1|^(-20:ℝ)) := by
    obtain ⟨hγ,hb,hP,hN⟩ := hJets j hj₃
    have hc (k : ℝ) := (((hUCont k).add (hECont.mul (hUCont (-20)))).const_mul CB)
    exact ⟨hExtTip hγ.abs (hc (-2-(j:ℝ))) (fun q hq h => (hOther q hq h j hj hj₃).1) q hq,
      hExtTip hb.abs (hc (-(j:ℝ))) (fun q hq h => (hOther q hq h j hj hj₃).2.1) q hq,
      hExtTip hN.abs (hc (-1-(j:ℝ))) (fun q hq h => (hOther q hq h j hj hj₃).2.2) q hq⟩
  have hSolI := Model2.isDoubleNullSolution_mono dev.solution hID hUniqueI
  have hFields := solution_bondiFields_powerChart (sub_pos.mpr ha1) hSneg hSolS
  have hValue (q : ℝ × ℝ) (hq : q ∈ T) (huq : q.1 = uIn) : |scalar q| ≤ C₀ := by
    obtain ⟨p,hp,rfl⟩ := hq
    have heval : w (F p) = p := Prod.ext rfl
      (negativePowerChart_inverse (sub_pos.mpr ha1).ne' (hSneg hp))
    change |φ (w (F p))| ≤ C₀
    rw [heval]
    apply hIncoming V0 hV0 Ωb rb φb hBg hBgCenter eps hεI Ω r φ hSolI hCentre hData
      (hSolS.2.2.2.2.1.of_le (by norm_num)) ?_ p hp huq
    intro x hx
    rw [← (hFields x hx).2.2]
    exact (hFirst (F x) (mem_image_of_mem F hx)).1
  have hInBound := hUniform (D := T) (r := R) (P := scalar) (W := W)
    (fun q hq _ => ⟨abs_nonneg _,(hLabels q hq).2.1⟩) hValue
    (fun q hq _ j hj hj₃ => hWeightedScalar q hq j hj hj₃)
  refine ⟨?_,hInBound,?_⟩
  · intro q hq j hj hj₃
    obtain ⟨hg,hb,hN⟩ := hQuant q hq j hj hj₃
    have hCBle : CB ≤ C_B := le_max_right _ _
    have hMle : M ≤ C_B := le_max_left _ _
    exact ⟨riiE1E_scale hg hCBle (by positivity),riiE1E_scale hb hCBle (by positivity),
      riiE1E_scale (hWeightedScalar q hq j hj hj₃) hMle (by positivity),
      riiE1E_scale hN hCBle (by positivity)⟩
  · obtain ⟨hEnds,hSlice⟩ := riiE1E_incomingPowerSlice hΛ hε.1 hut hd ha1
    exact riiE1E_bondiProfile hEnds hSlice hSolT.2.1 hSolT.2.2.2.1
      hSolT.2.2.2.2.1 hRV (fun v hv j hj => hInBound (uIn,v) hv rfl j hj)


end FirstStrip
end CriticalCollapse.Cond
