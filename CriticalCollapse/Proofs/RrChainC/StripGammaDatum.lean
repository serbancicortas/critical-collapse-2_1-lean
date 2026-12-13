module

public import CriticalCollapse.Proofs.Rrx294.ApproximateFields
public import CriticalCollapse.Section4.GammaA
public import CriticalCollapse.Proofs.RrChainC.StripRadiusSourceBound

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory Rrx294

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7(d), source L.1606 and
L.2655): changing the seed at the common corner preserves logarithmic
control of a positive reciprocal template when the same nonnegative
transport contribution is added to both seeds. -/
theorem strip2B_logSeedComparison {S T I E : ℝ}
    (hS : 0 < S) (hT : 0 < T) (hI : 0 ≤ I)
    (hE : 0 ≤ E) (hlog : |Real.log (T/S)| ≤ E) :
    |Real.log ((T+I)/(S+I))| ≤ E := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp hlog
  have hl' : Real.exp (-E) * S ≤ T :=
    (le_div_iff₀ hS).mp ((Real.le_log_iff_exp_le (div_pos hT hS)).mp hlo)
  have hh' : T ≤ Real.exp E * S :=
    (div_le_iff₀ hS).mp ((Real.log_le_iff_le_exp (div_pos hT hS)).mp hhi)
  have hlI : Real.exp (-E)*I ≤ I := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hE)) hI
  have hhI : I ≤ Real.exp E*I := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.one_le_exp_iff.mpr hE) hI
  have hpos := div_pos (add_pos_of_pos_of_nonneg hT hI) (add_pos_of_pos_of_nonneg hS hI)
  exact abs_le.mpr ⟨(Real.le_log_iff_exp_le hpos).mpr
      ((le_div_iff₀ (add_pos_of_pos_of_nonneg hS hI)).mpr (by rw [mul_add]; exact add_le_add hl' hlI)),
    (Real.log_le_iff_le_exp hpos).mpr
      ((div_le_iff₀ (add_pos_of_pos_of_nonneg hS hI)).mpr (by rw [mul_add]; exact add_le_add hh' hhI))⟩

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7(d)): the literal Region I/II
template L.1373–1375 has exponential factors absent from L.2655. Its
normalized reciprocal is between the unweighted, corner-anchored
transport and that transport times exp(-|u|^rho/rho). This controls
the discrepancy without imposing the pure-power ODE on the exponential
template. -/
theorem strip2B_gammaTemplateComparison {c Λ u uEnd v : ℝ}
    (hv : v < 0) (hu : u ≤ uEnd) (hEnd : uEnd < 0)
    (hCurve : uCurve c Λ v = uEnd) (hρ : 0 < 2-alphaC c) :
    let b := c^2
    let rho := 2-alphaC c
    let S := (4 : ℝ)^(2*b-1/2)*|v|^b
    let I := |Λ|/(4*(b+2))*(|u|^(b+2)-|uEnd|^(b+2))
    let X := |u|^b/gammaA c Λ (u,v)
    0 < X ∧ S+I > 0 ∧
      Real.exp (- (|u|^rho/rho))*(S+I) ≤ X ∧ X ≤ S+I := by
  intro b rho S I X
  have hu0 := hu.trans_lt hEnd
  have hU := abs_pos.mpr hu0.ne
  have hUb : 0 < |u|^b := Real.rpow_pos_of_pos hU _
  have hb : 0 ≤ b := sq_nonneg c
  have hS : 0 < S := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _)
  let f := fun s : ℝ => |s|^(b+1)
  let E := fun s : ℝ => Real.exp ((|s|^rho-|u|^rho)/rho)
  let L := Real.exp (- (|u|^rho/rho))
  have hL : 0 < L := Real.exp_pos _
  have hAt (s : ℝ) (hs : s ∈ Icc u uEnd) : L ≤ E s ∧ E s ≤ 1 := by
    have hs0 := hs.2.trans_lt hEnd
    have hsU : |s| ≤ |u| := by rw [abs_of_neg hs0,abs_of_neg hu0]; linarith only [hs.1]
    have hpow := Real.rpow_le_rpow (abs_nonneg s) hsU hρ.le
    have hpow0 := Real.rpow_nonneg (abs_nonneg s) rho
    exact ⟨Real.exp_le_exp.mpr ((le_div_iff₀ hρ).mpr (by
      rw [neg_mul,div_mul_cancel₀ _ hρ.ne']; linarith only [hpow0])),
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hpow) hρ.le)⟩
  have hc : ContinuousOn f (Icc u uEnd) :=
    continuous_abs.continuousOn.rpow_const
      (fun s hs => Or.inl (abs_pos.mpr (hs.2.trans_lt hEnd).ne).ne')
  have hpowC : ContinuousOn (fun s : ℝ => |s|^rho) (Icc u uEnd) :=
    continuous_abs.continuousOn.rpow_const
      (fun s hs => Or.inl (abs_pos.mpr (hs.2.trans_lt hEnd).ne).ne')
  have hec : ContinuousOn E (Icc u uEnd) :=
    Real.continuous_exp.comp_continuousOn ((hpowC.sub continuousOn_const).div_const rho)
  have hInt : (∫ s in u..uEnd, f s) = (|u|^(b+2)-|uEnd|^(b+2))/(b+2) := by
    have hD (s : ℝ) (hs : s ∈ Icc u uEnd) :
        HasDerivAt (fun t : ℝ => -(-t)^(b+2)/(b+2)) (f s) s := by
      have hs0 := hs.2.trans_lt hEnd
      have hne : b+2 ≠ 0 := by linarith
      convert ((((hasDerivAt_id s).neg).rpow_const (p := b+2)
        (Or.inl (neg_pos.mpr hs0).ne')).neg).div_const (b+2) using 1
      · rfl
      · change |s|^(b+1) = -(-1*(b+2)*(-s)^(b+2-1))/(b+2)
        rw [abs_of_neg hs0,show b+2-1 = b+1 by ring]
        field_simp
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hD s (by simpa only [uIcc_of_le hu] using hs))
      (hc.intervalIntegrable_of_Icc hu)
    convert h using 1
    rw [abs_of_neg hu0,abs_of_neg hEnd]
    ring
  have hIeq : I = |Λ|/4*(∫ s in u..uEnd, f s) := by
    rw [hInt]
    dsimp only [I]
    field_simp
  have hI0 : 0 ≤ I := by
    rw [hIeq]
    exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hu (fun _ _ => by dsimp [f]; positivity))
  have hPE : L*(∫ s in u..uEnd, f s) ≤ (∫ s in u..uEnd, f s*E s) ∧
      (∫ s in u..uEnd, f s*E s) ≤ (∫ s in u..uEnd, f s) := by
    constructor
    · rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hu ((hc.const_mul L).intervalIntegrable_of_Icc hu)
        ((hc.mul hec).intervalIntegrable_of_Icc hu)
        (fun s hs => by rw [mul_comm L]; exact mul_le_mul_of_nonneg_left (hAt s hs).1 (by dsimp [f]; positivity))
    · exact intervalIntegral.integral_mono_on hu ((hc.mul hec).intervalIntegrable_of_Icc hu)
        (hc.intervalIntegrable_of_Icc hu)
        (fun s hs => by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (hAt s hs).2 (show 0 ≤ f s by dsimp [f]; positivity))
  have hX : X = S*E uEnd+|Λ|/4*(∫ s in u..uEnd, f s*E s) := by
    dsimp only [X, gammaA]
    rw [div_inv_eq_mul,hCurve,intervalIntegral.integral_symm u uEnd]
    have hi : (∫ s in u..uEnd, |s|^(c^2+1)/|u|^(c^2)*
        Real.exp ((|s|^(2-alphaC c)-|u|^(2-alphaC c))/(2-alphaC c))) =
        (∫ s in u..uEnd, f s*E s)/|u|^b := by
      rw [← intervalIntegral.integral_div]
      apply intervalIntegral.integral_congr
      intro s _
      dsimp [f,E,b,rho]
      ring
    rw [hi]
    change |u|^b*(4^(2*b-1/2)*(|v|^b/|u|^b)*E uEnd -
       |Λ|/4*(-((∫ s in u..uEnd, f s*E s)/|u|^b))) = _
    dsimp only [S]
    field_simp
    ring
  have hlo := mul_le_mul_of_nonneg_left (hAt uEnd (right_mem_Icc.mpr hu)).1 hS.le
  have hhi := mul_le_mul_of_nonneg_left (hAt uEnd (right_mem_Icc.mpr hu)).2 hS.le
  have hLo : L*(S+I) ≤ X := by
    rw [hX,hIeq]
    have h := mul_le_mul_of_nonneg_left hPE.1 (show 0 ≤ |Λ|/4 by positivity)
    nlinarith only [hlo,h]
  have hHi : X ≤ S+I := by
    rw [hX,hIeq]
    have h := mul_le_mul_of_nonneg_left hPE.2 (show 0 ≤ |Λ|/4 by positivity)
    nlinarith only [hhi,h]
  have hSI := add_pos_of_pos_of_nonneg hS hI0
  exact ⟨(mul_pos hL hSI).trans_le hLo,hSI,hLo,hHi⟩

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7(d)): the first-strip
relative error controls the logarithmic error once its magnitude is at
most one half. -/
theorem strip2B_logOfRelativeBound {x : ℝ} (hx : |x-1| ≤ 1/2) :
    |Real.log x| ≤ 2*|x-1| := by
  have hx₀ : 0 < x := by linarith only [(abs_le.mp hx).1]
  have hx₁ : 1/2 ≤ x := by linarith only [(abs_le.mp hx).1]
  have hlow : -(2*|x-1|) ≤ 1-x⁻¹ := by
    rw [show 1-x⁻¹ = (x-1)/x by field_simp]
    apply (le_div_iff₀ hx₀).mpr
    have hh := mul_le_mul_of_nonneg_left hx₁ (show 0 ≤ 2*|x-1| by positivity)
    linarith only [hh,neg_abs_le (x-1)]
  exact abs_le.mpr ⟨hlow.trans (Real.one_sub_inv_le_log_of_pos hx₀),
    (Real.log_le_sub_one_of_pos hx₀).trans (by
      linarith only [le_abs_self (x-1),abs_nonneg (x-1)])⟩

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7(d)): the relative errors
from the first strip at the seam point and the common outgoing corner
control the second-strip incoming logarithmic error. The exponential
template discrepancy is included explicitly in the constant. -/
theorem strip2B_incomingGammaDatum {c Λ u uEnd v VEnd γ A : ℝ}
    {gEnd : ℝ → ℝ}
    (hv : v < 0) (hu : u ≤ uEnd) (hEnd : uEnd < 0)
    (hCurve : uCurve c Λ v = uEnd) (hρ : 0 < 2-alphaC c)
    (hγ : 0 < γ) (hOut : 0 < gEnd VEnd) (hA : 0 ≤ A) :
    let rho := 2-alphaC c
    |Real.log (γ/gammaA c Λ (u,v))| ≤ A*|u|^rho →
    |Real.log (gEnd VEnd/gammaA c Λ (uEnd,v))| ≤ A*|uEnd|^rho →
    |Real.log (γ/stripGammaA Λ (c^2) uEnd gEnd (u,VEnd))| ≤ (2*A+rho⁻¹)*|u|^rho := by
  intro rho hOld hCorner
  let b := c^2
  let S := (4 : ℝ)^(2*b-1/2)*|v|^b
  let I := |Λ|/(4*(b+2))*(|u|^(b+2)-|uEnd|^(b+2))
  let X := |u|^b/gammaA c Λ (u,v)
  let T := |uEnd|^b/gEnd VEnd
  have hS : 0 < S := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _)
  have hI : 0 ≤ I := by
    have hU : |uEnd| ≤ |u| := by rw [abs_of_neg hEnd,abs_of_neg (hu.trans_lt hEnd)]; linarith
    exact mul_nonneg (by dsimp only [b]; positivity)
      (sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg uEnd) hU (by dsimp [b]; positivity)))
  have hP := Real.rpow_pos_of_pos (abs_pos.mpr (hu.trans_lt hEnd).ne) b
  have hPT := Real.rpow_pos_of_pos (abs_pos.mpr hEnd.ne) b
  have hT : 0 < T := div_pos hPT hOut
  obtain ⟨hX,hSI,hlo,hhi⟩ := strip2B_gammaTemplateComparison hv hu hEnd hCurve hρ
  change 0 < X at hX
  change 0 < S+I at hSI
  change Real.exp (-(|u|^rho/rho))*(S+I) ≤ X at hlo
  change X ≤ S+I at hhi
  have hOldP : 0 < gammaA c Λ (u,v) := (div_pos_iff.mp hX).resolve_right
    (fun h => hP.not_gt h.1) |>.2
  have hCornerId : |uEnd|^b/gammaA c Λ (uEnd,v) = S := by
    dsimp only [gammaA]
    rw [hCurve,intervalIntegral.integral_same,mul_zero,sub_zero,sub_self,zero_div,Real.exp_zero,mul_one,
      div_inv_eq_mul]
    change |uEnd|^b * (4^(2*b-1/2)*(|v|^b/|uEnd|^b)) = S
    dsimp only [S]
    field_simp
  have hCornerP : 0 < gammaA c Λ (uEnd,v) := by
    have hh : 0 < |uEnd|^b/gammaA c Λ (uEnd,v) := hCornerId ▸ hS
    exact ((div_pos_iff.mp hh).resolve_right (fun h => hPT.not_gt h.1)).2
  have hSeedLog : |Real.log (T/S)| ≤ A*|uEnd|^rho := by
    have hh : T/S = (gEnd VEnd/gammaA c Λ (uEnd,v))⁻¹ := by
      rw [← hCornerId]
      dsimp only [T]
      field_simp
    rw [hh,Real.log_inv,abs_neg]
    exact hCorner
  have hSeed := strip2B_logSeedComparison hS hT hI (by positivity) hSeedLog
  have hXlog : |Real.log (X/(S+I))| ≤ |u|^rho/rho := by
    have hl := (le_div_iff₀ hSI).mpr hlo
    have hh : X/(S+I) ≤ 1 := (div_le_iff₀ hSI).mpr (by simpa only [one_mul] using hhi)
    refine abs_le.mpr ⟨(Real.le_log_iff_exp_le (div_pos hX hSI)).mpr hl,?_⟩
    exact (Real.log_nonpos (div_pos hX hSI).le hh).trans (by positivity)
  have hTIp := add_pos_of_pos_of_nonneg hT hI
  have hNew : γ/stripGammaA Λ b uEnd gEnd (u,VEnd) =
      (γ/gammaA c Λ (u,v))*((T+I)/(S+I))*(X/(S+I))⁻¹ := by
    change γ/(|u|^b/(T+I)) = _
    dsimp only [X]
    field_simp
  have hU : |uEnd| ≤ |u| := by rw [abs_of_neg hEnd,abs_of_neg (hu.trans_lt hEnd)]; linarith
  have hpp := Real.rpow_le_rpow (abs_nonneg uEnd) hU hρ.le
  rw [hNew,Real.log_mul (mul_ne_zero (div_pos hγ hOldP).ne' (div_pos hTIp hSI).ne')
    (inv_ne_zero (div_pos hX hSI).ne'),Real.log_mul (div_pos hγ hOldP).ne' (div_pos hTIp hSI).ne',
    Real.log_inv]
  calc
    _ ≤ |Real.log (γ/gammaA c Λ (u,v))| + |Real.log ((T+I)/(S+I))| +
        |Real.log (X/(S+I))| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      exact add_le_add
        (abs_add_le (Real.log (γ/gammaA c Λ (u,v))) (Real.log ((T+I)/(S+I)))) le_rfl
    _ ≤ A*|u|^rho+A*|u|^rho+|u|^rho/rho :=
      add_le_add (add_le_add hOld (hSeed.trans (mul_le_mul_of_nonneg_left hpp hA))) hXlog
    _ = _ := by ring

end CriticalCollapse.RrChainC
