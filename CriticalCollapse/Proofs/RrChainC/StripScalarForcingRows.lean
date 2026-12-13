module

public import CriticalCollapse.Proofs.RrChainC.StripCouplingRow

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.5–2.6): a pointwise
forcing bound integrates on the full closed rectangle and on each
closed subrectangle, including a collapsed outgoing interval. -/
theorem strip2B_integralRectangle_le {u uEnd VEnd V : ℝ}
    (hu : u ≤ uEnd) (hV : VEnd ≤ V) {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc u uEnd ×ˢ Icc VEnd V))
    (hg : ContinuousOn g (Icc u uEnd ×ˢ Icc VEnd V))
    (hle : ∀ p ∈ Icc u uEnd ×ˢ Icc VEnd V, f p ≤ g p) :
    (∫ s in u..uEnd, ∫ t in VEnd..V, f (s,t)) ≤
      ∫ s in u..uEnd, ∫ t in VEnd..V, g (s,t) := by
  apply intervalIntegral.integral_mono_on (μ := volume) hu
    (strip2B_outerIntervalIntegrable hu hV hf).1 (strip2B_outerIntervalIntegrable hu hV hg).1
  intro s hs
  have hmap : MapsTo (fun t => (s,t)) (Icc VEnd V) (Icc u uEnd ×ˢ Icc VEnd V) :=
    fun t ht => ⟨hs,ht⟩
  exact intervalIntegral.integral_mono_on hV
    ((hf.comp (continuous_const.prodMk continuous_id).continuousOn hmap).intervalIntegrable_of_Icc hV)
    ((hg.comp (continuous_const.prodMk continuous_id).continuousOn hmap).intervalIntegrable_of_Icc hV)
    (fun t ht => hle _ (hmap ht))

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.5–2.6): continuous
scalar forcing terms can be integrated row by row on the closed rectangle. -/
theorem strip2B_integralRectangle_add {u uEnd VEnd V : ℝ}
    (hu : u ≤ uEnd) (hV : VEnd ≤ V) {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc u uEnd ×ˢ Icc VEnd V))
    (hg : ContinuousOn g (Icc u uEnd ×ˢ Icc VEnd V)) :
    (∫ s in u..uEnd, ∫ t in VEnd..V, (f+g) (s,t)) =
      (∫ s in u..uEnd, ∫ t in VEnd..V, f (s,t)) +
      (∫ s in u..uEnd, ∫ t in VEnd..V, g (s,t)) := by
  rw [← intervalIntegral.integral_add (strip2B_outerIntervalIntegrable hu hV hf).1
    (strip2B_outerIntervalIntegrable hu hV hg).1]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hu] at hs
  have hmap : MapsTo (fun t => (s,t)) (Icc VEnd V) (Icc u uEnd ×ˢ Icc VEnd V) :=
    fun t ht => ⟨hs,ht⟩
  exact intervalIntegral.integral_add
    ((hf.comp (continuous_const.prodMk continuous_id).continuousOn hmap).intervalIntegrable_of_Icc hV)
    ((hg.comp (continuous_const.prodMk continuous_id).continuousOn hmap).intervalIntegrable_of_Icc hV)

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.5–2.6): integrate the four
scalar forcing rows with their corrected cone powers. The incoming
error couples to A2, the outgoing error to D, and the other two rows
have coefficients independent of both bootstrap constants. -/
theorem strip2B_scalarForcingIntegral {T U W a q rho K KF KP KI KO M1 M2 d1 d2 : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hU1 : U ≤ 1) (hW : 0 < W)
    (ha : 0 ≤ a) (hq : 0 ≤ q) (hrho : 0 ≤ rho) (hrhoa : rho ≤ a+1)
    (hbeta : 0 ≤ a+3-2*rho) (hbalance : rho*(q+2) = a+2) (hK : 1 ≤ K)
    (hKF : 0 ≤ KF) (hKP : 0 ≤ KP) (hKI : 0 ≤ KI) (hKO : 0 ≤ KO)
    (hM2 : 0 ≤ M2) (hwidth : W ≤ K*T^rho)
    {f g G : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-U) (-T) ×ˢ Icc (-W) 0))
    (hg : ContinuousOn g (Icc (-U) (-T) ×ˢ Icc (-W) 0))
    (hG : ContinuousOn G (Icc (-U) (-T) ×ˢ Icc (-W) 0))
    (hA : ∀ t ∈ Icc (-W) 0, (∫ s in -U..-T, |s|^a*f (s,t)^2) ≤ M2*U^d2)
    (hD : (∫ s in -U..-T, ∫ t in -W..0, |s|^(-1 : ℝ)*g (s,t)^2) ≤ M1*U^d1)
    (hsource : ∀ p ∈ Icc (-U) (-T) ×ˢ Icc (-W) 0,
      |p.1| *G p^2 ≤
        KF*(|p.1|^(-3 : ℝ)*(|p.1|^(a+2)+W^(q+1))^2) +
        KP*(|p.1|^(2*a)*(T^(2*a+3)+|p.2|^q)) +
        KI*((|p.1|^(a+2)+W^(q+1))^2/|p.1| *f p^2) +
        KO*(|p.1|^(2*a+1)*g p^2)) :
    (∫ s in -U..-T, ∫ t in -W..0, |s| *G (s,t)^2) ≤
      KF*(K+K^(2*(q+1)+1))*U^(2*a+2-rho) +
      KP*(K+K^(q+1))*U^(3*a+3-rho) +
      KI*(K*(1+K^(q+1))^2)*M2*U^(d2+a+3-rho) +
      KO*M1*U^(d1+2*a+2) := by
  have hU := hT.trans_le hTU
  have hu := neg_le_neg hTU
  have hV : -W ≤ (0 : ℝ) := neg_nonpos.mpr hW.le
  let S := Icc (-U) (-T) ×ˢ Icc (-W) 0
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
  have hraw := strip2B_integralRectangle_le hu hV (continuous_fst.abs.continuousOn.mul (hG.pow 2))
    (((hFC.add hPC).add hIC).add hOC) hsource
  rw [strip2B_integralRectangle_add hu hV ((hFC.add hPC).add hIC) hOC,
    strip2B_integralRectangle_add hu hV (hFC.add hPC) hIC,
    strip2B_integralRectangle_add hu hV hFC hPC] at hraw
  simp only [intervalIntegral.integral_const_mul] at hraw
  have hforce : (∫ s in -U..-T, ∫ t in -W..0, F (s,t)) ≤
      (K+K^(2*(q+1)+1))*U^(2*a+2-rho) := by
    have he : (∫ s in -U..-T, ∫ _t : ℝ in -W..0, F (s,_t)) =
        W*(∫ s in -U..-T, |s|^(-3 : ℝ)*(|s|^(a+2)+W^(q+1))^2) := by
      simp only [F,intervalIntegral.integral_const,sub_neg_eq_add,zero_add,smul_eq_mul]
      rw [← intervalIntegral.integral_const_mul]
    rw [he]
    exact strip2B_uniformForcingRow hT hTU hU1 hW ha (by linarith) hrho hrhoa
      (by nlinarith only [hbalance]) hK hwidth
  have happ := strip2B_uniformApproximateScalarRow hT hTU hU1 hW ha hq hrho hrhoa hbalance hK hwidth
  have hcouple := strip2B_couplingIntegral hT hTU hU1 hW (m := q+1) (by linarith)
    hrho (by linarith) hbeta (by convert hbalance using 1; ring)
    (by linarith) hM2 hwidth hf hA
  have hout : (∫ s in -U..-T, ∫ t in -W..0, O (s,t)) ≤ M1*U^(d1+2*a+2) := by
    have h := strip2B_weightedIntegralComparison (p := (-1 : ℝ)) (beta := 2*a+2)
      hu (neg_neg_of_pos hT) hV (by linarith) hg
    rw [show (-1 : ℝ)+(2*a+2) = 2*a+1 by ring, abs_neg, abs_of_pos hU] at h
    refine h.trans ((mul_le_mul_of_nonneg_left hD (Real.rpow_nonneg hU.le _)).trans_eq ?_)
    rw [mul_comm, mul_assoc, ← Real.rpow_add hU]
    ring_nf
  refine hraw.trans ?_
  convert add_le_add
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hforce hKF)
      (mul_le_mul_of_nonneg_left happ hKP)) (mul_le_mul_of_nonneg_left hcouple hKI))
    (mul_le_mul_of_nonneg_left hout hKO) using 1; ring

end CriticalCollapse.RrChainC
