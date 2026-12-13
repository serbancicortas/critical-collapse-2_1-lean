module

public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripSource
public import CriticalCollapse.Proofs.RrChainB.Chart
public import CriticalCollapse.Proofs.RrChainA.TableActual
public import CriticalCollapse.Proofs.Rrx294.ParameterCurve

@[expose] public section

namespace CriticalCollapse.Cond

open Set NCData RrChainB Rrx294

/-- At a matching point the B1 and C23 bulk weights for the first and
second corrected lapse derivatives imply the sharp RR-F1-CH weights.
The comparison uses only the source parameter box and chart
distortion, with a coefficient uniform before the cutoffs and data. -/
theorem rrF1Ch_matchingLapseWeight {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ M > 0, ∀ (j : ℝ), 1 ≤ j → j ≤ 2 → ∀ {c eps X W Wcorr : ℝ},
      c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) → 0 ≤ eps → eps ≤ 1/16 →
      0 < X → X ≤ 1 →
      let a := (cEps c eps)^2
      let b := 1-a
      let m := 1/(2*b)
      let β := 2-alphaC (cEps c eps)
      W = (curveCoeffEps c Λ eps)^b*X^β →
      0 ≤ Wcorr → Wcorr ≤ 2*W →
      X^(j*(a+1))+Wcorr^(m-j)*X^(-(1/2):ℝ) ≤ M*W^(m-j)*X^(-(1/2):ℝ) := by
  obtain ⟨Klo,hKlo,_,_,hK⟩ := rrP_uniformCurveCoefficient hn hΛ
  let L := min 1 Klo
  let Lp := L^(n:ℝ)
  have hL : 0 < L := lt_min one_pos hKlo
  have hL₁ : L ≤ 1 := min_le_left _ _
  have hLp : 0 < Lp := Real.rpow_pos_of_pos hL _
  refine ⟨Lp⁻¹+(2:ℝ)^(n:ℝ), by positivity, ?_⟩
  intro j hj₁ hj₂ c eps X W Wcorr hc he₀ he₁ hX hX₁ a b m β hW hWcorr hCompare
  obtain ⟨hc₀,hc₁⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc₀ hc₁ he₀ he₁
  have ha₀ : 3/4 ≤ a := hShift.2.2.2.1.le
  have ha₁ : a < 1 := hShift.2.2.2.2.1.trans_lt hc₁
  have hb : 0 < b := sub_pos.mpr ha₁
  have hb₁ : b ≤ 1 := by dsimp only [b]; linarith
  have hm₂ : 2 ≤ m := by
    apply (le_div_iff₀ (mul_pos (by norm_num) hb)).mpr
    dsimp only [b]
    linarith
  have hmn : m ≤ n := by
    have hn₀ : (0:ℝ) ≤ n := by positivity
    have hBase : (n:ℝ)*(2*(1-c^2)) = 1 := by
      rw [hc]
      field_simp
      ring
    exact (div_le_iff₀ (mul_pos (by norm_num) hb)).mpr
      (hBase.symm.trans_le (mul_le_mul_of_nonneg_left
        (by dsimp only [b,a]; linarith only [hShift.2.2.2.2.1]) hn₀))
  let K := (curveCoeffEps c Λ eps)^b
  have hPosK : 0 < curveCoeffEps c Λ eps := hKlo.trans_le (hK c eps hc he₀ he₁).1
  have hKL : L ≤ K := by
    have hLbase : L ≤ curveCoeffEps c Λ eps :=
      (min_le_right _ _).trans (hK c eps hc he₀ he₁).1
    calc
      L = L^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ L^b := Real.rpow_le_rpow_of_exponent_ge hL hL₁ hb₁
      _ ≤ K := Real.rpow_le_rpow hL.le hLbase hb.le
  have hKpow : Lp ≤ K^(m-j) :=
    (Real.rpow_le_rpow_of_exponent_ge hL hL₁ (by linarith only [hmn, hj₁])).trans
      (Real.rpow_le_rpow hL.le hKL (sub_nonneg.mpr (hj₂.trans hm₂)))
  have hβeq : β = b*(a+2) := by dsimp [β, alphaC, a, b]; ring
  have hβ : 0 ≤ β := by rw [hβeq]; exact mul_nonneg hb.le (by linarith)
  have hβm : β*m = (a+2)/2 := by
    rw [hβeq]
    dsimp only [m]
    field_simp [hb.ne']
  have hExp : β*(m-j)-(1/2:ℝ) ≤ j*(a+1) := by
    have hβj : 0 ≤ β*j := mul_nonneg hβ (zero_le_one.trans hj₁)
    have hjA := mul_le_mul_of_nonneg_right hj₁ (show 0 ≤ a+1 by linarith)
    nlinarith only [hβm, hβj, hjA, ha₀]
  have hWeight : W^(m-j)*X^(-(1/2):ℝ) =
      K^(m-j)*X^(β*(m-j)-(1/2:ℝ)) := by
    rw [hW, Real.mul_rpow (Real.rpow_nonneg hPosK.le _) (by positivity), ← Real.rpow_mul hX.le,
      mul_assoc, ← Real.rpow_add hX]
    rfl
  have hIncoming : X^(j*(a+1)) ≤ Lp⁻¹*(W^(m-j)*X^(-(1/2):ℝ)) := by
    rw [hWeight, ← mul_assoc]
    apply (Real.rpow_le_rpow_of_exponent_ge hX hX₁ hExp).trans
    apply le_mul_of_one_le_left (by positivity)
    simpa [div_eq_inv_mul] using (one_le_div hLp).mpr hKpow
  have hOutgoing : Wcorr^(m-j)*X^(-(1/2):ℝ) ≤
      (2:ℝ)^(n:ℝ)*(W^(m-j)*X^(-(1/2):ℝ)) := by
    have hW₀ : 0 ≤ W := by rw [hW]; positivity
    have hPow := Real.rpow_le_rpow hWcorr hCompare (sub_nonneg.mpr (hj₂.trans hm₂))
    rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hW₀] at hPow
    have hTwo : (2:ℝ)^(m-j) ≤ (2:ℝ)^(n:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hmn, hj₁])
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (hPow.trans (mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg hW₀ _)))
      (Real.rpow_nonneg hX.le _)
  calc
    _ ≤ _ := add_le_add hIncoming hOutgoing
    _ = _ := by ring

/-- Away from zero outgoing label, the un-subtracted C23 third
derivative bound and the leading-term bound both have the requested
matching-curve weight after changing the uniform coefficient. -/
theorem rrF1Ch_matchingThirdAwayWeight {N Wmin : ℝ} (hWmin : 0 < Wmin) (hN : 2 ≤ N) :
    ∃ M > 0, ∀ {a m X W Wcorr : ℝ},
      0 ≤ a → 2 ≤ m → m ≤ N → 0 < X → X ≤ 1 → Wmin ≤ W →
      (1/2:ℝ)*W ≤ Wcorr → Wcorr ≤ 2*W →
      X^(3*a+3)+Wcorr^(m-2)*X^(-(1/2):ℝ)+Wcorr^(m-3)*X^(-(1/2):ℝ)+
        W^(m-3)*X^(-(1/2):ℝ) ≤ M*W^(m-2)*X^(-(1/2):ℝ) := by
  let L := min 1 Wmin
  have hL : 0 < L := lt_min one_pos hWmin
  have hL₁ : L ≤ 1 := min_le_left _ _
  let Lp := L^N
  have hLp : 0 < Lp := Real.rpow_pos_of_pos hL _
  let K := (2:ℝ)^N
  refine ⟨Lp⁻¹+K+(K+1)*Wmin⁻¹, by positivity, ?_⟩
  intro a m X W Wcorr ha hm hmN hX hX₁ hWmin' hLow hHigh
  have hW := hWmin.trans_le hWmin'
  have hWcorr : 0 < Wcorr := (mul_pos (by norm_num) hW).trans_le hLow
  let A := W^(m-2)*X^(-(1/2):ℝ)
  have hXp : 1 ≤ X^(-(1/2):ℝ) := by
    rw [← Real.rpow_zero X]
    exact Real.rpow_le_rpow_of_exponent_ge hX hX₁ (by norm_num)
  have hA : Lp ≤ A := by
    calc
      Lp ≤ L^(m-2) := Real.rpow_le_rpow_of_exponent_ge hL hL₁ (by linarith)
      _ ≤ W^(m-2) := Real.rpow_le_rpow hL.le ((min_le_right _ _).trans hWmin') (by linarith)
      _ ≤ A := le_mul_of_one_le_right (by positivity) hXp
  have hIncoming : X^(3*a+3) ≤ Lp⁻¹*A :=
    (Real.rpow_le_one hX.le hX₁ (by positivity)).trans
      (by simpa [div_eq_inv_mul] using (one_le_div hLp).mpr hA)
  have hPow (k : ℝ) (hk : |k| ≤ N) : Wcorr^k ≤ K*W^k := by
    let q := Wcorr/W
    have hq : 0 < q := div_pos hWcorr hW
    have hqlo : (1/2:ℝ) ≤ q := (le_div_iff₀ hW).mpr hLow
    have hqhi : q ≤ 2 := (div_le_iff₀ hW).mpr hHigh
    have hEq : Wcorr = q*W := (div_mul_cancel₀ Wcorr hW.ne').symm
    have hqPow : q^k ≤ K := by
      by_cases hk₀ : 0 ≤ k
      · exact (Real.rpow_le_rpow hq.le hqhi hk₀).trans
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) ((le_abs_self k).trans hk))
      · have hi : q⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ hq (by norm_num)]
          simpa only [one_div] using hqlo
        rw [show q^k = (q⁻¹)^(-k) by rw [Real.inv_rpow hq.le, ← Real.rpow_neg hq.le, neg_neg]]
        exact (Real.rpow_le_rpow (inv_nonneg.mpr hq.le) hi (by linarith)).trans
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) ((neg_le_abs k).trans hk))
    rw [hEq, Real.mul_rpow hq.le hW.le]
    exact mul_le_mul_of_nonneg_right hqPow (by positivity)
  have hExp (j : ℝ) (hj₁ : 2 ≤ j) (hj₂ : j ≤ 3) : |m-j| ≤ N := by
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hSecond : Wcorr^(m-2)*X^(-(1/2):ℝ) ≤ K*A := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hPow _ (hExp _ le_rfl (by norm_num))) (by positivity)
  have hLose : W^(m-3)*X^(-(1/2):ℝ) ≤ Wmin⁻¹*A := by
    rw [show m-3 = -1+(m-2) by ring, Real.rpow_add hW, Real.rpow_neg_one, mul_assoc]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hWmin hWmin') (by positivity)
  have hThird : Wcorr^(m-3)*X^(-(1/2):ℝ) ≤ K*(Wmin⁻¹*A) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hLose (by positivity))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hPow _ (hExp _ (by norm_num) le_rfl)) (by positivity)
  calc
    _ ≤ _ := add_le_add (add_le_add (add_le_add hIncoming hSecond) hThird) hLose
    _ = _ := by ring

/-- The B2 third-lapse bound away from a vanishing outgoing label
also controls the signed remainder, with a uniform coefficient before
the point and the side. -/
theorem rrF1Ch_thirdRemainderAway {N Wmin C : ℝ}
    (hWmin : 0 < Wmin) (hN : 2 ≤ N) (hC : 0 < C) :
    ∃ C' > 0, ∀ {a m X W Wcorr H L lead : ℝ},
      0 ≤ a → 2 ≤ m → m ≤ N → 0 < X → X ≤ 1 → Wmin ≤ W →
      (1/2:ℝ)*W ≤ Wcorr → Wcorr ≤ 2*W → |H| ≤ Real.log 2 →
      |L| ≤ C*(X^(3*a+3)+Wcorr^(m-2)*X^(-(1/2):ℝ)+Wcorr^(m-3)*X^(-(1/2):ℝ)) →
      |lead| ≤ 10*(2*N)^3*X^(-(1/2):ℝ)*W^(m-3) →
      |L-Real.exp (-3*H)*lead| ≤ C'*W^(m-2)*X^(-(1/2):ℝ) := by
  obtain ⟨M,hM,hWeight⟩ := rrF1Ch_matchingThirdAwayWeight hWmin hN
  let K := max C (80*(2*N)^3)
  have hK : 0 < K := hC.trans_le (le_max_left _ _)
  refine ⟨K*M, mul_pos hK hM,?_⟩
  intro a m X W Wcorr H L lead ha hm hmN hX hX₁ hW hLo hHi hH hL hLead
  have hW₀ : 0 < W := hWmin.trans_le hW
  have hWcorr₀ : 0 < Wcorr := (mul_pos (by norm_num) hW₀).trans_le hLo
  have hE : Real.exp (-H) ≤ 2 := (rrF1ChDef_jacobianBounds (abs_neg H ▸ hH)).2
  have hExp : Real.exp (-3*H) ≤ 8 := by
    rw [show -3*H = (3:ℕ)*(-H) by push_cast; ring, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hE 3).trans_eq (by norm_num)
  have hLead' : |Real.exp (-3*H)*lead| ≤ K*(W^(m-3)*X^(-(1/2):ℝ)) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ 8*(10*(2*N)^3*X^(-(1/2):ℝ)*W^(m-3)) :=
        mul_le_mul hExp hLead (abs_nonneg _) (by norm_num)
      _ = (80*(2*N)^3)*(W^(m-3)*X^(-(1/2):ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hL' : |L| ≤ K*(X^(3*a+3)+Wcorr^(m-2)*X^(-(1/2):ℝ)+Wcorr^(m-3)*X^(-(1/2):ℝ)) :=
    hL.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have h := mul_le_mul_of_nonneg_left (hWeight ha hm hmN hX hX₁ hW hLo hHi) hK.le
  rw [mul_add] at h
  exact (abs_sub _ _).trans ((add_le_add hL' hLead').trans
    (h.trans_eq (by ring)))

/-- The matching label has a uniform positive lower bound whenever
the incoming matching time stays a fixed distance from zero. -/
theorem rrF1Ch_matchingPowerLower {n : ℕ} {Λ δ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hδ : 0 < δ) :
    ∃ Wmin > 0, ∀ {c eps X : ℝ},
      c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) → 0 ≤ eps → eps ≤ 1/16 →
      δ ≤ X → X ≤ 1 →
      let a := (cEps c eps)^2
      Wmin ≤ (curveCoeffEps c Λ eps)^(1-a)*X^(2-alphaC (cEps c eps)) := by
  obtain ⟨Klo,hKlo,_,_,hK⟩ := rrP_uniformCurveCoefficient hn hΛ
  let L := min 1 Klo
  have hL : 0 < L := lt_min one_pos hKlo
  refine ⟨L*δ,mul_pos hL hδ,?_⟩
  intro c eps X hc he₀ he₁ hδX hX₁ a
  obtain ⟨hc₀,hc₁⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc₀ hc₁ he₀ he₁
  have ha₀ : (3/4:ℝ) ≤ a := hShift.2.2.2.1.le
  have ha₁ : a < 1 := hShift.2.2.2.2.1.trans_lt hc₁
  have hb₀ : 0 ≤ 1-a := sub_nonneg.mpr ha₁.le
  have hb₁ : 1-a ≤ 1 := by linarith
  have hβ : 2-alphaC (cEps c eps) ≤ 1 := by
    change 2-a*(a+1) ≤ 1
    nlinarith only [ha₀, sq_nonneg (a-3/4)]
  have hC : L ≤ (curveCoeffEps c Λ eps)^(1-a) := calc
    L = L^(1:ℝ) := (Real.rpow_one _).symm
    _ ≤ L^(1-a) := Real.rpow_le_rpow_of_exponent_ge hL (min_le_left _ _) hb₁
    _ ≤ _ := Real.rpow_le_rpow hL.le ((min_le_right _ _).trans (hK c eps hc he₀ he₁).1) hb₀
  have hX := hδ.trans_le hδX
  have hP : X ≤ X^(2-alphaC (cEps c eps)) := calc
    X = X^(1:ℝ) := (Real.rpow_one X).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hX hX₁ hβ
  exact mul_le_mul hC (hδX.trans hP) hδ.le (hL.le.trans hC)

end CriticalCollapse.Cond
