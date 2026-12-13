module

public import CriticalCollapse.Proofs.RrChainD.KernelWeights

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Rrx294 MeasureTheory

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.2): the small cone
threshold is chosen from the source coefficients before either cone or
epsilon. The positive absorption margin is valid for every source n. -/
theorem strip2G_scalarConeThreshold {H K a m : ℝ}
    (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m) :
    ∃ R > 0, R ≤ 1 ∧
      4*H^2*K^(3*m)*R^((a+1)/2-(a+2)/(2*m)) ≤ (1 : ℝ)/2 := by
  let theta := (a+1)/2-(a+2)/(2*m)
  have ht : 0 < theta := strip2G_absorptionMargin ha hm
  let M := max 1 (8*H^2*K^(3*m))
  have hM : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := by linarith
  let R := M^(-1/theta)
  have hR : 0 < R := Real.rpow_pos_of_pos hM0 _
  have hR1 : R ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM (div_nonpos_of_nonpos_of_nonneg (by norm_num) ht.le)
  have he : R^theta = M⁻¹ := by
    dsimp only [R]
    rw [← Real.rpow_mul hM0.le]
    have hmul : (-1/theta)*theta = -1 := by field_simp
    rw [hmul,Real.rpow_neg_one]
  refine ⟨R,hR,hR1,?_⟩
  change 4*H^2*K^(3*m)*R^theta ≤ (1 : ℝ)/2
  rw [he, ← div_eq_mul_inv]
  apply (div_le_iff₀ hM0).mpr
  have HM := le_max_right 1 (8*H^2*K^(3*m))
  change 8*H^2*K^(3*m) ≤ M at HM
  linarith only [HM]

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.2): the outgoing
width absorbs the half-power time loss in the free scalar source. -/
theorem strip2G_scalarWidthHalfBound {T W K a m : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1) (hW : 0 ≤ W) (hK : 0 ≤ K)
    (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m)
    (hwidth : W ≤ K*T^((a+2)/(2*m))) :
    W^m*T^(-(1 : ℝ)/2) ≤ K^m := by
  have hpow := Real.rpow_le_rpow hW hwidth (by linarith : 0 ≤ m)
  rw [Real.mul_rpow hK (Real.rpow_nonneg hT.le _), ← Real.rpow_mul hT.le] at hpow
  have he : (a+2)/(2*m)*m-(1 : ℝ)/2 = (a+1)/2 := by field_simp; ring
  calc
    _ ≤ (K^m*T^((a+2)/(2*m)*m))*T^(-(1 : ℝ)/2) := by gcongr
    _ = K^m*T^((a+1)/2) := by
      rw [mul_assoc, ← Real.rpow_add hT]
      congr 1
      apply congrArg (fun z => T^z)
      linarith only [he]
    _ ≤ K^m := mul_le_of_le_one_right (Real.rpow_nonneg hK _)
      (Real.rpow_le_one hT.le hT1 (by linarith))

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.2): both initial
edges supply the full free term of the square-root scalar transports.
The only width loss is explicitly absorbed, with a coefficient before
all cone scales and including the zero outgoing edge. -/
theorem strip2G_scalarFreeData {uIn uEnd wEnd R K H C a m : ℝ}
    {X Y A : ℝ × ℝ → ℝ}
    (hEnd : uEnd < 0) (hw : wEnd < 0) (hR : |uIn| ≤ R) (hR1 : R ≤ 1)
    (hK : 0 ≤ K) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m)
    (hwidth : |wEnd| ≤ K*|uEnd|^((a+2)/(2*m)))
    (hA : ContinuousOn A (strip2 uIn uEnd wEnd))
    (hY : ContinuousOn Y (strip2 uIn uEnd wEnd))
    (hAbound : ∀ p ∈ strip2 uIn uEnd wEnd,
      A p ≤ H*(|p.1|^(a+1)+|p.2|^(2*m-1)*|p.1|^(-1 : ℝ)))
    (hXdata : ∀ w ∈ Icc wEnd 0,
      |X (uEnd,w)| ≤ C*(|uEnd|^(a+(3 : ℝ)/2)+|w|^(m-1)))
    (hYdata : ∀ u ∈ Icc uIn uEnd, |Y (u,wEnd)| ≤ C*|u|^(-(1 : ℝ)/2)) :
    ∀ p ∈ strip2 uIn uEnd wEnd,
      |X (uEnd,p.2)| + (∫ s in p.1..uEnd, A (s,p.2)*|Y (s,wEnd)|) ≤
      (C+H*C*(1+2*K^m))*(|p.1|^(a+(3 : ℝ)/2)+|p.2|^(m-1)) := by
  let D := strip2 uIn uEnd wEnd
  intro p hp
  rcases p with ⟨u,w⟩
  have hT : 0 < |uEnd| := abs_pos.mpr hEnd.ne
  have hU : 0 < |u| := abs_pos.mpr (hp.2.1.trans_lt hEnd).ne
  have hTU : |uEnd| ≤ |u| := by
    rw [abs_of_neg hEnd,abs_of_neg (hp.2.1.trans_lt hEnd)]
    linarith only [hp.2.1]
  have hU1 : |u| ≤ 1 := by
    have hni : uIn < 0 := hp.1.trans_lt (hp.2.1.trans_lt hEnd)
    rw [abs_of_neg (hp.2.1.trans_lt hEnd)]
    have hRi := hR.trans hR1
    rw [abs_of_neg hni] at hRi
    linarith only [hp.1,hRi]
  have hW : |w| ≤ |wEnd| := by
    rw [abs_of_nonpos hp.2.2.2,abs_of_neg hw]
    linarith only [hp.2.2.1]
  have hhalf := strip2G_scalarWidthHalfBound hT (hTU.trans hU1) (abs_nonneg w) hK ha hm (hW.trans hwidth)
  have hspatial : |w|^(2*m-1)*|uEnd|^(-(1 : ℝ)/2) ≤ K^m*|w|^(m-1) := by
    have he : |w|^(2*m-1) = |w|^(m-1)*|w|^m := by
      rw [← Real.rpow_add_of_nonneg (abs_nonneg w) (by linarith) (by linarith)]
      congr 1
      ring
    rw [he]
    have H := mul_le_mul_of_nonneg_left hhalf (Real.rpow_nonneg (abs_nonneg w) (m-1))
    nlinarith only [H]
  have hsource : ∀ s ∈ Icc u uEnd,
      A (s,w)*|Y (s,wEnd)| ≤
        H*C*(|s|^(a+(1 : ℝ)/2)+|w|^(2*m-1)*|s|^(-(3 : ℝ)/2)) := by
    intro s hs
    have hsI : s ∈ Icc uIn uEnd := ⟨hp.1.trans hs.1,hs.2⟩
    have hsP : (s,w) ∈ D := ⟨hsI.1,hsI.2,hp.2.2⟩
    have hs0 : 0 < |s| := abs_pos.mpr (hs.2.trans_lt hEnd).ne
    have H1 := mul_le_mul (hAbound (s,w) hsP) (hYdata s hsI) (abs_nonneg _)
      (by positivity : 0 ≤ H*(|s|^(a+1)+|w|^(2*m-1)*|s|^(-1 : ℝ)))
    have t1 : |s|^(a+1)*|s|^(-(1 : ℝ)/2) = |s|^(a+(1 : ℝ)/2) := by
      rw [← Real.rpow_add hs0]
      congr 1
      ring
    have t2 : |s|^(-1 : ℝ)*|s|^(-(1 : ℝ)/2) = |s|^(-(3 : ℝ)/2) := by
      rw [← Real.rpow_add hs0]
      norm_num
    calc
      _ ≤ (H*(|s|^(a+1)+|w|^(2*m-1)*|s|^(-1 : ℝ)))*(C*|s|^(-(1 : ℝ)/2)) := H1
      _ = H*C*(|s|^(a+1)*|s|^(-(1 : ℝ)/2)+|w|^(2*m-1)*(|s|^(-1 : ℝ)*|s|^(-(1 : ℝ)/2))) := by ring
      _ = _ := by rw [t1,t2]
  have hmap : MapsTo (fun s => (s,w)) (Icc u uEnd) D := by
    intro s hs
    exact ⟨hp.1.trans hs.1,hs.2,hp.2.2⟩
  have hYi : IntervalIntegrable (fun s => A (s,w)*|Y (s,wEnd)|) volume u uEnd := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hp.2.1]
    exact (hA.comp (continuousOn_id.prodMk continuousOn_const) hmap).mul
      (hY.abs.comp (continuousOn_id.prodMk continuousOn_const)
        (fun s hs => ⟨hp.1.trans hs.1,hs.2,le_rfl,hw.le⟩))
  have hPi := (strip2_powerIntegrable hp.2.1 hEnd (a+(1 : ℝ)/2)).add
    ((strip2_powerIntegrable hp.2.1 hEnd (-(3 : ℝ)/2)).const_mul (|w|^(2*m-1)))
  have HI : (∫ s in u..uEnd, A (s,w)*|Y (s,wEnd)|) ≤
      H*C*(|u|^(a+(3 : ℝ)/2)+2*K^m*|w|^(m-1)) := by
    calc
      _ ≤ ∫ s in u..uEnd, H*C*(|s|^(a+(1 : ℝ)/2)+|w|^(2*m-1)*|s|^(-(3 : ℝ)/2)) :=
        intervalIntegral.integral_mono_on hp.2.1 hYi (hPi.const_mul _) hsource
      _ = H*C*((∫ s in u..uEnd, |s|^(a+(1 : ℝ)/2))+
          |w|^(2*m-1)*(∫ s in u..uEnd, |s|^(-(3 : ℝ)/2))) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (strip2_powerIntegrable hp.2.1 hEnd _) ((strip2_powerIntegrable hp.2.1 hEnd _).const_mul _),
          intervalIntegral.integral_const_mul]
      _ ≤ _ := by
        have I1 := (strip2_powerIntegralUpper hp.2.1 hEnd (show -1 < a+(1 : ℝ)/2 by linarith)).trans
          (div_le_self (by positivity) (by linarith : 1 ≤ a+(1 : ℝ)/2+1))
        have e1 : a+(1 : ℝ)/2+1 = a+(3 : ℝ)/2 := by ring
        rw [e1] at I1
        have I2 := strip2_powerIntegralLowerScale hp.2.1 hEnd (show -(3 : ℝ)/2 < -1 by norm_num)
        norm_num only [show -(3 : ℝ)/2+1 = -(1 : ℝ)/2 by norm_num, neg_neg] at I2
        have I2' := mul_le_mul_of_nonneg_left I2 (Real.rpow_nonneg (abs_nonneg w) (2*m-1))
        have I2'' : |w|^(2*m-1)*(∫ s in u..uEnd, |s|^(-(3 : ℝ)/2)) ≤ 2*K^m*|w|^(m-1) := by
          nlinarith only [I2',hspatial]
        exact mul_le_mul_of_nonneg_left (add_le_add I1 I2'') (mul_nonneg hH hC)
  have HD := (hXdata w hp.2.2).trans
    (by gcongr : C*(|uEnd|^(a+(3 : ℝ)/2)+|w|^(m-1)) ≤ C*(|u|^(a+(3 : ℝ)/2)+|w|^(m-1)))
  have hn1 : 0 ≤ H*C*|w|^(m-1) := by positivity
  have hn2 : 0 ≤ H*C*(2*K^m)*|u|^(a+(3 : ℝ)/2) := by positivity
  nlinarith only [HI,HD,hn1,hn2]

end CriticalCollapse.RrChainD
