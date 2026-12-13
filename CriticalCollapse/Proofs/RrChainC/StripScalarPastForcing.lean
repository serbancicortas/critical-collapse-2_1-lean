module

public import CriticalCollapse.Proofs.RrChainC.StripScalarForcingRows

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.5–2.6): the four forcing rows
retain their corrected powers when integration stops at an arbitrary
point of the second strip. Only the two explicit nonnegative data
majorants are integrated up to zero. The terms containing the unknown
scalar error are integrated over the available rectangle. -/
theorem strip2B_scalarPastForcingIntegral {T U W V a q rho K KF KP KI KO M1 M2 d1 d2 : ℝ}
    (hV : V ∈ Icc (-W) 0) (hT : 0 < T) (hTU : T ≤ U) (hU1 : U ≤ 1) (hW : 0 < W)
    (ha : 0 ≤ a) (hq : 0 ≤ q) (hrho : 0 ≤ rho) (hrhoa : rho ≤ a+1)
    (hbeta : 0 ≤ a+3-2*rho) (hbalance : rho*(q+2) = a+2) (hK : 1 ≤ K)
    (hKF : 0 ≤ KF) (hKP : 0 ≤ KP) (hKI : 0 ≤ KI) (hKO : 0 ≤ KO)
    (hM2 : 0 ≤ M2) (hwidth : W ≤ K*T^rho)
    {f g G : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-U) (-T) ×ˢ Icc (-W) V))
    (hg : ContinuousOn g (Icc (-U) (-T) ×ˢ Icc (-W) V))
    (hG : ContinuousOn G (Icc (-U) (-T) ×ˢ Icc (-W) V))
    (hA : ∀ t ∈ Icc (-W) V, (∫ s in -U..-T, |s|^a*f (s,t)^2) ≤ M2*U^d2)
    (hD : (∫ s in -U..-T, ∫ t in -W..V, |s|^(-1 : ℝ)*g (s,t)^2) ≤ M1*U^d1)
    (hsource : ∀ p ∈ Icc (-U) (-T) ×ˢ Icc (-W) V,
      |p.1| *G p^2 ≤
        KF*(|p.1|^(-3 : ℝ)*(|p.1|^(a+2)+W^(q+1))^2) +
        KP*(|p.1|^(2*a)*(T^(2*a+3)+|p.2|^q)) +
        KI*((|p.1|^(a+2)+W^(q+1))^2/|p.1| *f p^2) +
        KO*(|p.1|^(2*a+1)*g p^2)) :
    (∫ s in -U..-T, ∫ t in -W..V, |s| *G (s,t)^2) ≤
      KF*(K+K^(2*(q+1)+1))*U^(2*a+2-rho) +
      KP*(K+K^(q+1))*U^(3*a+3-rho) +
      KI*(K*(1+K^(q+1))^2)*M2*U^(d2+a+3-rho) +
      KO*M1*U^(d1+2*a+2) := by
  have hU := hT.trans_le hTU
  have hu := neg_le_neg hTU
  have hV0 := hV.1.trans hV.2
  let S := Icc (-U) (-T) ×ˢ Icc (-W) V
  have hc (p : ℝ) : ContinuousOn (fun z : ℝ × ℝ => |z.1|^p) S :=
    continuous_fst.abs.continuousOn.rpow_const (fun z hz =>
      Or.inl (abs_pos.mpr (hz.1.2.trans_lt (neg_neg_of_pos hT)).ne).ne')
  have hb : ContinuousOn (fun z : ℝ × ℝ => |z.1|^(a+2)+W^(q+1)) S :=
    (hc (a+2)).add continuousOn_const
  let F : ℝ × ℝ → ℝ := fun p => |p.1|^(-3 : ℝ)*(|p.1|^(a+2)+W^(q+1))^2
  let P : ℝ × ℝ → ℝ := fun p => |p.1|^(2*a)*(T^(2*a+3)+|p.2|^q)
  let I : ℝ × ℝ → ℝ := fun p => (|p.1|^(a+2)+W^(q+1))^2/|p.1| *f p^2
  let O : ℝ × ℝ → ℝ := fun p => |p.1|^(2*a+1)*g p^2
  have hF : ContinuousOn F S := (hc (-3)).mul (hb.pow 2)
  have hP : ContinuousOn P S := (hc (2*a)).mul (continuousOn_const.add
    ((Real.continuous_rpow_const hq).comp continuous_snd.abs).continuousOn)
  have hI : ContinuousOn I S :=
    ((hb.pow 2).div continuous_fst.abs.continuousOn
      (fun z hz => (abs_pos.mpr (hz.1.2.trans_lt (neg_neg_of_pos hT)).ne).ne')).mul (hf.pow 2)
  have hO : ContinuousOn O S := (hc (2*a+1)).mul (hg.pow 2)
  have hFC := hF.const_mul KF
  have hPC := hP.const_mul KP
  have hIC := hI.const_mul KI
  have hOC := hO.const_mul KO
  have hraw := strip2B_integralRectangle_le hu hV.1 (continuous_fst.abs.continuousOn.mul (hG.pow 2))
    (((hFC.add hPC).add hIC).add hOC) hsource
  rw [strip2B_integralRectangle_add hu hV.1 ((hFC.add hPC).add hIC) hOC,
    strip2B_integralRectangle_add hu hV.1 (hFC.add hPC) hIC,
    strip2B_integralRectangle_add hu hV.1 hFC hPC] at hraw
  simp only [intervalIntegral.integral_const_mul] at hraw
  have hfull {J : ℝ × ℝ → ℝ}
      (hJ : ContinuousOn J (Icc (-U) (-T) ×ˢ Icc (-W) 0))
      (hJ0 : ∀ p ∈ Icc (-U) (-T) ×ˢ Icc (-W) 0, 0 ≤ J p) :
      (∫ s in -U..-T, ∫ t in -W..V, J (s,t)) ≤
        ∫ s in -U..-T, ∫ t in -W..0, J (s,t) := by
    apply intervalIntegral.integral_mono_on (μ := volume) hu
      (strip2B_outerIntervalIntegrable hu hV.1
        (hJ.mono (prod_mono (Subset.rfl) (Icc_subset_Icc_right hV.2)))).1
      (strip2B_outerIntervalIntegrable hu hV0 hJ).1
    intro s hs
    have hmap : MapsTo (fun t => (s,t)) (Icc (-W) 0) (Icc (-U) (-T) ×ˢ Icc (-W) 0) :=
      fun t ht => ⟨hs,ht⟩
    apply intervalIntegral.integral_mono_interval (μ := volume) le_rfl hV.1 hV.2
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      exact hJ0 _ (hmap (Ioc_subset_Icc_self ht))
    · exact (hJ.comp (continuous_const.prodMk continuous_id).continuousOn hmap)
        |>.intervalIntegrable_of_Icc hV0
  have hc0 (p : ℝ) : ContinuousOn (fun z : ℝ × ℝ => |z.1|^p) (Icc (-U) (-T) ×ˢ Icc (-W) 0) :=
    continuous_fst.abs.continuousOn.rpow_const (fun z hz =>
      Or.inl (abs_pos.mpr (hz.1.2.trans_lt (neg_neg_of_pos hT)).ne).ne')
  have hforceFull : (∫ s in -U..-T, ∫ t in -W..0, F (s,t)) ≤
      (K+K^(2*(q+1)+1))*U^(2*a+2-rho) := by
    have he : (∫ s in -U..-T, ∫ t : ℝ in -W..0, F (s,t)) =
        W*(∫ s in -U..-T, |s|^(-3 : ℝ)*(|s|^(a+2)+W^(q+1))^2) := by
      simp only [F,intervalIntegral.integral_const,sub_neg_eq_add,zero_add,smul_eq_mul]
      rw [← intervalIntegral.integral_const_mul]
    rw [he]
    exact strip2B_uniformForcingRow hT hTU hU1 hW ha (by linarith) hrho hrhoa
      (by nlinarith only [hbalance]) hK hwidth
  have hforce := (hfull (J := F) ((hc0 (-3)).mul (((hc0 (a+2)).add continuousOn_const).pow 2))
    (fun p _ => show 0 ≤ F p by dsimp [F]; positivity)).trans hforceFull
  have happ := (hfull (J := P) ((hc0 (2*a)).mul (continuousOn_const.add
    ((Real.continuous_rpow_const hq).comp continuous_snd.abs).continuousOn))
    (fun p _ => show 0 ≤ P p by dsimp [P]; positivity)).trans
    (strip2B_uniformApproximateScalarRow hT hTU hU1 hW ha hq hrho hrhoa hbalance hK hwidth)
  let B := (1+K^(q+1))^2*U^(a+3-2*rho)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hcouple := strip2B_integralRectangle_le hu hV.1 hI
    (((hc a).mul (hf.pow 2)).const_mul B)
    (fun p hp => by
      have hp0 := hp.1.2.trans_lt (neg_neg_of_pos hT)
      have hTx : T ≤ |p.1| := by rw [abs_of_neg hp0]; linarith only [hp.1.2]
      have hxU : |p.1| ≤ U := by rw [abs_of_neg hp0]; linarith only [hp.1.1]
      have hh := strip2B_couplingCoefficient hT hTx hxU hU1 hW.le
        (show 0 ≤ q+1 by linarith) hrho (by linarith) hbeta
        (by convert hbalance using 1; ring) (show 0 ≤ K by linarith) hwidth
      exact (mul_le_mul_of_nonneg_right hh (sq_nonneg (f p))).trans_eq (by dsimp [B]; ring))
  simp only [intervalIntegral.integral_const_mul] at hcouple
  have hslice := strip2B_integratedSliceEnergy hu (neg_neg_of_pos hT) hV.1 hf hA
  have hWU : V-(-W) ≤ K*U^rho := (show V-(-W) ≤ W by linarith only [hV.2]).trans
    (hwidth.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hT.le hTU hrho) (by linarith)))
  have hcouple' : (∫ s in -U..-T, ∫ t in -W..V, I (s,t)) ≤
      (K*(1+K^(q+1))^2)*M2*U^(d2+a+3-rho) := calc
    _ ≤ B*((V-(-W))*(M2*U^d2)) := hcouple.trans (mul_le_mul_of_nonneg_left hslice hB)
    _ ≤ B*((K*U^rho)*(M2*U^d2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hWU (by positivity)) hB
    _ = _ := by
      dsimp [B]
      calc
        _ = (K*(1+K^(q+1))^2)*M2*((U^(a+3-2*rho)*U^rho)*U^d2) := by ring
        _ = _ := by rw [← Real.rpow_add hU,← Real.rpow_add hU]; congr 2; ring
  have hout : (∫ s in -U..-T, ∫ t in -W..V, O (s,t)) ≤ M1*U^(d1+2*a+2) := by
    have h := strip2B_weightedIntegralComparison (p := (-1 : ℝ)) (beta := 2*a+2)
      hu (neg_neg_of_pos hT) hV.1 (by linarith) hg
    rw [show (-1 : ℝ)+(2*a+2) = 2*a+1 by ring, abs_neg, abs_of_pos hU] at h
    refine h.trans ((mul_le_mul_of_nonneg_left hD (Real.rpow_nonneg hU.le _)).trans_eq ?_)
    rw [mul_comm, mul_assoc, ← Real.rpow_add hU]
    ring_nf
  refine hraw.trans ?_
  convert add_le_add
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hforce hKF)
      (mul_le_mul_of_nonneg_left happ hKP)) (mul_le_mul_of_nonneg_left hcouple' hKI))
    (mul_le_mul_of_nonneg_left hout hKO) using 1
  ring

end CriticalCollapse.RrChainC
