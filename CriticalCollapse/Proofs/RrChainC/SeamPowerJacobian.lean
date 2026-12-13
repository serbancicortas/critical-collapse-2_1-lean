module

public import CriticalCollapse.Proofs.EpsChainB.NegativePowerChart
public import CriticalCollapse.Proofs.RrChainA.ParameterLayer

@[expose] public section

namespace CriticalCollapse.RrChainC
open Set EpsChainB

/-- RR-F1-L4 (RR-F1-DOWNSTREAM §4(i), RR-P6). Express the ratio of the
two chart Jacobians in a common physical coordinate. When the power
exponents differ, the Jacobian between the two power coordinates
appears in the constant logarithmic lapse shift along the seam. -/
theorem rrF1L4_seamPowerJacobian {lo hi v p q H J : ℝ} {F G : ℝ → ℝ}
    {I K : Set ℝ} (hlohi : lo < hi) (hvI : v ∈ Icc lo hi)
    (hv : v < 0) (hp : 0 < p) (hq : 0 < q) (hJ : 0 < J)
    (hmF : MapsTo (negativePowerChart p) (Icc lo hi) I)
    (hmG : MapsTo (negativePowerChart q) (Icc lo hi) K)
    (hF : HasDerivWithinAt F (Real.exp H) I (negativePowerChart p v))
    (hG : HasDerivWithinAt G J K (negativePowerChart q v)) :
    let first := derivWithin (F ∘ negativePowerChart p) (Icc lo hi) v
    let second := derivWithin (G ∘ negativePowerChart q) (Icc lo hi) v
    first/second = Real.exp H/J*(p/q)*(-v)^(p-q) ∧
    Real.log (first/second) = H-Real.log J+Real.log (p/q)+(p-q)*Real.log (-v) := by
  intro first second
  have hPhysical := neg_pos.mpr hv
  have hFirst := (hF.comp v (negativePowerChart_hasDerivAt hv).hasDerivWithinAt hmF).derivWithin
    (uniqueDiffOn_Icc hlohi v hvI)
  have hSecond := (hG.comp v (negativePowerChart_hasDerivAt hv).hasDerivWithinAt hmG).derivWithin
    (uniqueDiffOn_Icc hlohi v hvI)
  change first = Real.exp H*(p*(-v)^(p-1)) at hFirst
  change second = J*(q*(-v)^(q-1)) at hSecond
  have hRatio : first/second = Real.exp H/J*(p/q)*(-v)^(p-q) := by
    rw [hFirst,hSecond,show p-q = (p-1)-(q-1) by ring,Real.rpow_sub hPhysical (p-1) (q-1)]
    ring
  refine ⟨hRatio,?_⟩
  rw [hRatio, Real.log_mul (mul_ne_zero (div_ne_zero (Real.exp_ne_zero _) hJ.ne')
       (div_ne_zero hp.ne' hq.ne')) (Real.rpow_pos_of_pos hPhysical _).ne',
    Real.log_mul (div_ne_zero (Real.exp_ne_zero _) hJ.ne') (div_ne_zero hp.ne' hq.ne'),
    Real.log_div (Real.exp_ne_zero _) hJ.ne',Real.log_exp,Real.log_rpow hPhysical]


/-- RR-F1-L4 (RR-F1-DOWNSTREAM §4(i)). The extra power-coordinate
term in the logarithmic lapse shift is bounded by the RR-P logarithmic
estimate and the parameter shift bound. -/
theorem rrF1L4_seamPowerCorrectionBound {p q v eps : ℝ}
    (hq : 0 < q) (hqp : q ≤ p) (hp : p ≤ 1)
    (hShift : p-q ≤ 2*eps) (hLog : eps*|Real.log (|v|)| ≤ 4*Real.log 2) :
    |Real.log (p/q)+(p-q)*Real.log (|v|)| ≤ Real.log q⁻¹+8*Real.log 2 := by
  have hpq : 0 < p/q := div_pos (hq.trans_le hqp) hq
  have hlog : 0 ≤ Real.log (p/q) := Real.log_nonneg ((le_div_iff₀ hq).2 (by simpa))
  have hLogRatio : Real.log (p/q) ≤ Real.log q⁻¹ := by
    apply Real.log_le_log hpq
    exact (div_le_div_of_nonneg_right hp hq.le).trans_eq (one_div q)
  have hShiftLog : (p-q)*|Real.log (|v|)| ≤ 8*Real.log 2 := by
    calc
      _ ≤ (2*eps)*|Real.log (|v|)| := mul_le_mul_of_nonneg_right hShift (abs_nonneg _)
      _ ≤ _ := by linarith only [hLog]
  calc
    _ ≤ |Real.log (p/q)|+|(p-q)*Real.log (|v|)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_of_nonneg hlog, abs_mul, abs_of_nonneg (sub_nonneg.mpr hqp)]
      exact add_le_add hLogRatio hShiftLog


/-- RR-F1-L4 (RR-P4 and RR-F1-DOWNSTREAM §4(i)). The logarithmic
power-coordinate correction at the actual matching seam, with bounds
uniform over the inherited cone and epsilon range. -/
theorem rrF1L4_seamPowerCorrectionOnSource {n : ℕ} {Λ η : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hη : 0 < η) :
    ∃ U > 0, ∃ e > 0, ∀ uIn ∈ Ico (-U) 0,
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ eps ∈ Ioo (0:ℝ) (min e (Elem.eps1 uIn)),
        let p := 1-(NCData.cEps c eps)^2
        let q := 1/(2*(n:ℝ))
        let v := Rrx294.epsilonSeam c Λ eps
        |Real.log (p/q)+(p-q)*Real.log (|v|)| ≤ Real.log (2*(n:ℝ))+8*Real.log 2 := by
  obtain ⟨U,hU,hU₁,B,hB,e,he,_,_,_,_,_,HP⟩ := RrChainA.rrP_sourceParameterLayer hn hΛ hη
  refine ⟨U,hU,e,he,?_⟩
  intro uIn hu c hc eps hep p q v
  obtain ⟨_,_,_,hPar,_,_,_,HC⟩ :=
    HP c eps hc hep.1 (hep.2.le.trans (min_le_left _ _))
  obtain ⟨_,hΔ₀,hΔ,hAE,_,_,_,_,_,_,_,_,_,_⟩ := hPar
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hq : 0 < q := by dsimp only [q]; positivity
  have hqRel : q = 1-c^2 := by
    dsimp only [q]
    rw [hc]
    field_simp
    ring
  have hpq : p-q = c^2-(NCData.cEps c eps)^2 := by
    dsimp only [p]
    rw [hqRel]
    ring
  have ht := Elem.uEps_neg hep.1
  have hce : NCData.cEps c eps ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans hAE)
  have hv : v < 0 := NCData.vCurveEps_neg c Λ eps (Elem.uEps eps) hΛ hce ht
  have heIn := hep.2.trans_le (min_le_right _ _)
  have hu₁ : -1 < uIn := by
    rcases (show -1 ≤ uIn by linarith [hu.1, hU₁]).eq_or_lt with h | h
    · rw [← h] at heIn
      norm_num [Elem.eps1] at heIn
      linarith only [heIn,hep.1]
    · exact h
  have hin : uIn ≤ Elem.uEps eps :=
    ((Elem.bn01_between_iff hu.2 hu₁ hep.1).2 heIn).1.le
  obtain ⟨_,_,_,_,Hlog,_⟩ := HC uIn hu
  have hLog := (Hlog (Elem.uEps eps,v) (Or.inr ⟨⟨hin,le_rfl,le_rfl,hv.le⟩,le_rfl⟩)).2.2.1
  have hqp : q ≤ p := by
    apply sub_nonneg.mp
    rw [hpq]
    exact (mul_nonneg hep.1.le (sq_nonneg c)).trans hΔ₀
  have hbound := rrF1L4_seamPowerCorrectionBound hq hqp
    (sub_le_self _ (sq_nonneg _)) (hpq.trans_le hΔ) hLog
  simpa only [q,one_div,inv_inv] using hbound

end CriticalCollapse.RrChainC
