module

public import CriticalCollapse.Proofs.CondRM61_omega.Ray
import CriticalCollapse.Proofs.CondRM61_omega.Quotient

/-!
Uniform zero-edge lapse estimate. The analytic proof structure follows
RrChainE/RaySourceAssembly and RaySourceUniform.
-/

@[expose] public section

namespace CriticalCollapse.Cond

open Set MeasureTheory DoubleNull

/-- From the zero-edge comparisons, integrate Ray u with the leading log
subtracted. The corner normalization fixes its integration constant. -/
private theorem rm61omega_fromSourceRows {A B c aExp alpha : ℝ}
    (hA : 2 ≤ A) (hB : 0 ≤ B) (hc : |c| ≤ 1)
    (halpha : 0 ≤ alpha) (halpha2 : alpha < 2) (hmargin : 2-alpha ≤ aExp+1) :
    ∃ Cw > 0, ∀ eta : ℝ, 0 ≤ eta → eta ≤ 1 → eta ≤ (2-alpha)/2 →
    ∀ (Λ left right eps : ℝ) (D DE : Set (ℝ × ℝ))
      (Ω r φ ΩE rE φE : ℝ × ℝ → ℝ),
      -1 ≤ left → left ≤ right → right < 0 → 0 ≤ eps → eps ≤ 1 →
      IsDoubleNullSolution 3 Λ D Ω r φ →
      IsDoubleNullSolution 3 Λ DE ΩE rE φE →
      (∀ x ∈ Icc left right, (x,0) ∈ D) →
      (∀ x ∈ Icc left right, (x,0) ∈ DE) →
      (∀ x ∈ Icc left right,
        |r (x,0) - |x| / 2| ≤ A*|x|^(aExp+2) ∧
        |-partialU D r (x,0)-1/2| ≤ A*|x|^(aExp+1) ∧
        abs (partialU D φ (x,0)-c/|x|) ≤ A*|x|^(1-alpha) ∧
        A⁻¹ ≤ -partialU D r (x,0) ∧ A⁻¹ ≤ -partialU DE rE (x,0)) →
      (∀ x ∈ Icc left right,
        |partialU DE rE (x,0)-partialU D r (x,0)| ≤ B*eps*|x|^(2-eta)) →
      (∀ x ∈ Icc left right,
        |partialU DE φE (x,0)-(1-eps)*partialU D φ (x,0)| ≤
          B*eps*|x|^(1-alpha-eta)) →
      rE (right,0) = r (right,0) →
      ΩE (right,0) = |right|^(-eps*c^2*(2-eps))*Ω (right,0) →
      ∀ u ∈ Icc left right,
        |Real.log (ΩE (u,0))-Real.log (Ω (u,0))| ≤ Cw*eps*(1+Real.log (1/|u|)) := by
  let M := (3*(2*A+B+2)^3+(2*A+B+2)^5)*(B+2*A)
  let Cw := 2+2*(A*B)+2*M/(2-alpha)
  have hA0 : 0 < A := by linarith only [hA]
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hgap : 0 < 2-alpha := by linarith only [halpha2]
  have hCw : 0 < Cw := by dsimp only [Cw]; positivity
  refine ⟨Cw,hCw,?_⟩
  intro eta heta heta1 hetaGap Λ left right eps D DE Ω r φ ΩE rE φE hleft hab hb he0 he1 hs hsE
    hline hlineE hrows hIncoming hScalar hcornerR hcornerO
  let d := fun x => -partialU D r (x,0)
  let dE := fun x => -partialU DE rE (x,0)
  let p := fun x => partialU D φ (x,0)
  let pE := fun x => partialU DE φE (x,0)
  let delta := fun x => Real.log ((ΩE (x,0))⁻¹*dE x)-Real.log ((Ω (x,0))⁻¹*d x)
  let ratio := fun x => Real.log (dE x/d x)
  let k := eps*c^2*(2-eps)
  let err := fun x => rE (x,0)*(pE x)^2/dE x-r (x,0)*(p x)^2/d x+k/|x|
  have hx0 (x : ℝ) (hx : x ∈ Icc left right) : x < 0 := hx.2.trans_lt hb
  have hU (x : ℝ) (hx : x ∈ Icc left right) : 0 < |x| := abs_pos.mpr (hx0 x hx).ne
  have hU1 (x : ℝ) (hx : x ∈ Icc left right) : |x| ≤ 1 := by
    rw [abs_of_neg (hx0 x hx)]
    linarith only [hx.1,hleft]
  have hd (x : ℝ) (hx : x ∈ Icc left right) : 0 < d x :=
    (inv_pos.mpr hA0).trans_le (hrows x hx).2.2.2.1
  have hdE (x : ℝ) (hx : x ∈ Icc left right) : 0 < dE x :=
    (inv_pos.mpr hA0).trans_le (hrows x hx).2.2.2.2
  have hpath : ContinuousOn (fun x : ℝ => ((x,0) : ℝ × ℝ)) (Icc left right) := by fun_prop
  have hdc : ContinuousOn d (Icc left right) :=
    ((contDiffOn_partialU (n := 3) hs.2.2.2.1 hs.2.1).continuousOn.comp hpath hline).neg
  have hdEc : ContinuousOn dE (Icc left right) :=
    ((contDiffOn_partialU (n := 3) hsE.2.2.2.1 hsE.2.1).continuousOn.comp hpath hlineE).neg
  have hpc : ContinuousOn p (Icc left right) :=
    (contDiffOn_partialU (n := 2) hs.2.2.2.2.1 hs.2.1).continuousOn.comp hpath hline
  have hpEc : ContinuousOn pE (Icc left right) :=
    (contDiffOn_partialU (n := 2) hsE.2.2.2.2.1 hsE.2.1).continuousOn.comp hpath hlineE
  have hrc := hs.2.2.2.1.continuousOn.comp hpath hline
  have hrEc := hsE.2.2.2.1.continuousOn.comp hpath hlineE
  have herrc : ContinuousOn err (Icc left right) :=
    (((hrEc.mul (hpEc.pow 2)).div hdEc (fun x hx => (hdE x hx).ne')).sub
      ((hrc.mul (hpc.pow 2)).div hdc (fun x hx => (hd x hx).ne'))).add
      (continuousOn_const.div continuous_abs.continuousOn (fun x hx => (hU x hx).ne'))
  have hderr (x : ℝ) (hx : x ∈ Icc left right) : |dE x-d x| ≤ B*eps*|x|^(2-eta) := by
    simpa only [d,dE,neg_sub_neg,abs_sub_comm] using hIncoming x hx
  have hratio (x : ℝ) (hx : x ∈ Icc left right) : |ratio x| ≤ (A*B)*eps := by
    have h := rm61omega_logRadiusRatio hA0 (hrows x hx).2.2.2.1 (hrows x hx).2.2.2.2
      (show |dE x-d x| ≤ B*(eps*|x|^(2-eta)) by simpa only [mul_assoc] using hderr x hx)
    have hpw : |x|^(2-eta) ≤ 1 := Real.rpow_le_one (abs_nonneg x) (hU1 x hx)
      (by linarith only [heta1])
    calc
      _ ≤ A*B*(eps*|x|^(2-eta)) := h
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hpw (mul_nonneg (mul_nonneg hA0.le hB) he0)]
  have htrace (x : ℝ) (hx : x ∈ Icc left right) :
      HasDerivWithinAt (fun y => r (y,0)) (partialU D r (x,0)) (Icc left right) x := by
    have ht : HasDerivWithinAt (fun y : ℝ => ((y,0) : ℝ × ℝ)) (1,0) (Icc left right) x := by
      simpa using (hasDerivWithinAt_id x (Icc left right)).prodMk
        (hasDerivWithinAt_const x (Icc left right) (0 : ℝ))
    simpa only [partialU,Function.comp_def] using
      (hs.2.2.2.1.differentiableOn (by norm_num) _ (hline x hx)).hasFDerivWithinAt.comp_hasDerivWithinAt x ht hline
  have htraceE (x : ℝ) (hx : x ∈ Icc left right) :
      HasDerivWithinAt (fun y => rE (y,0)) (partialU DE rE (x,0)) (Icc left right) x := by
    have ht : HasDerivWithinAt (fun y : ℝ => ((y,0) : ℝ × ℝ)) (1,0) (Icc left right) x := by
      simpa using (hasDerivWithinAt_id x (Icc left right)).prodMk
        (hasDerivWithinAt_const x (Icc left right) (0 : ℝ))
    simpa only [partialU,Function.comp_def] using
      (hsE.2.2.2.1.differentiableOn (by norm_num) _ (hlineE x hx)).hasFDerivWithinAt.comp_hasDerivWithinAt x ht hlineE
  have hradius (x : ℝ) (hx : x ∈ Icc left right) :
      |rE (x,0)-r (x,0)| ≤ B*eps*|x|^(3-eta) := by
    have hsub : Icc x right ⊆ Icc left right := fun y hy => ⟨hx.1.trans hy.1,hy.2⟩
    exact rm61_radiusFromIncoming hx.2 hb hB he0 heta1
      (fun y hy => (htrace y (hsub hy)).mono hsub)
      (fun y hy => (htraceE y (hsub hy)).mono hsub)
      ((contDiffOn_partialU (n := 3) hs.2.2.2.1 hs.2.1).continuousOn.comp hpath hline |>.mono hsub)
      ((contDiffOn_partialU (n := 3) hsE.2.2.2.1 hsE.2.1).continuousOn.comp hpath hlineE |>.mono hsub)
      hcornerR (fun y hy => hIncoming y (hsub hy))
  have hrho : 0 < 2-alpha-eta := by linarith only [hetaGap,hgap]
  have herr (x : ℝ) (hx : x ∈ Icc left right) : |err x| ≤ M*eps*|x|^((2-alpha-eta)-1) := by
    have h := rm61omega_sourceRemainder hA hB (hU x hx) (hU1 x hx)
      halpha heta hrho.le hmargin he0 he1 hc (hrows x hx).1 (hrows x hx).2.2.1
      (hrows x hx).2.1 (hrows x hx).2.2.2.1 (hrows x hx).2.2.2.2
      (hradius x hx) (hScalar x hx) (hderr x hx)
    have heq : (2-alpha-eta)-1 = 1-alpha-eta := by ring
    simpa only [M,err,k,p,pE,d,dE,heq,mul_assoc,mul_left_comm,mul_comm] using h
  have hdelta (x : ℝ) (hx : x ∈ Icc left right) :
      HasDerivWithinAt delta (k/x+err x) (Icc left right) x := by
    have H := rm61omega_zeroEdgeDifference hs hsE hline hlineE hx
      (by have h := hd x hx; dsimp only [d] at h; linarith only [h])
      (by have h := hdE x hx; dsimp only [dE] at h; linarith only [h])
    convert H using 1
    dsimp only [k,err,p,pE,d,dE]
    rw [abs_of_neg (hx0 x hx)]
    field_simp
    ring
  have hidentity (x : ℝ) (hx : x ∈ Icc left right) :
      Real.log (ΩE (x,0))-Real.log (Ω (x,0)) = ratio x-delta x := by
    have H := rm61omega_logIdentity (hs.2.2.2.2.2.1 _ (hline x hx))
      (hsE.2.2.2.2.2.1 _ (hlineE x hx))
      (show partialU D r (x,0) < 0 by have h := hd x hx; dsimp only [d] at h; linarith only [h])
      (show partialU DE rE (x,0) < 0 by have h := hdE x hx; dsimp only [dE] at h; linarith only [h])
    simpa only [ratio,delta,d,dE,neg_div_neg_eq] using H
  have hrb : right ∈ Icc left right := right_mem_Icc.mpr hab
  have hcorner : delta right = k*Real.log |right|+ratio right := by
    have H := hidentity right hrb
    rw [hcornerO,Real.log_mul (Real.rpow_pos_of_pos (hU right hrb) _).ne'
      (hs.2.2.2.2.2.1 _ (hline right hrb)).ne',Real.log_rpow (hU right hrb)] at H
    dsimp only [k]
    nlinarith only [H]
  intro u hu
  have hsub : Icc u right ⊆ Icc left right := fun x hx => ⟨hu.1.trans hx.1,hx.2⟩
  have hc2 : c^2 ≤ 1 := by nlinarith only [sq_abs c,pow_le_pow_left₀ (abs_nonneg c) hc 2]
  have H := rm61omega_rayRemainder hu.2 hb (hleft.trans hu.1) he0 he1 hc2
    hrho hM (mul_nonneg hA0.le hB)
    (fun x hx => (hdelta x (hsub hx)).mono hsub)
    ((herrc.mono hsub).intervalIntegrable_of_Icc hu.2)
    (fun x hx => herr x (hsub hx)) hcorner (fun x hx => hratio x (hsub hx))
  have hcoef : 2+2*(A*B)+M/(2-alpha-eta) ≤ Cw := by
    have H := div_le_div_of_nonneg_left hM (by positivity : 0 < (2-alpha)/2)
      (by linarith only [hetaGap] : (2-alpha)/2 ≤ 2-alpha-eta)
    dsimp only [Cw]
    have heq : M/((2-alpha)/2) = 2*M/(2-alpha) := by field_simp
    linarith only [H,heq]
  have hlog0 : 0 ≤ 1+Real.log (1/|u|) := by
    have h := Real.log_nonneg ((one_le_div (hU u hu)).mpr (hU1 u hu))
    linarith only [h]
  rw [hidentity u hu]
  exact H.2.trans (by gcongr)

/-- Choose the incoming and epsilon cutoffs that give a positive lower
bound for each Ray-u denominator. The logarithmic coefficient is uniform in eta. -/
theorem rm61omega_uniformSourceRows {A B c aExp alpha : ℝ}
    (hA : 4 ≤ A) (hB : 0 ≤ B) (hc : |c| ≤ 1)
    (halpha : 0 ≤ alpha) (halpha2 : alpha < 2) (hmargin : 2-alpha ≤ aExp+1) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∃ eps0 > 0, eps0 ≤ 1 ∧
    ∃ Cw > 0, ∀ eta : ℝ, 0 ≤ eta → eta ≤ 1 → eta ≤ (2-alpha)/2 →
    ∀ (Λ left right eps : ℝ) (D DE : Set (ℝ × ℝ))
      (Ω r φ ΩE rE φE : ℝ × ℝ → ℝ),
      -U0 ≤ left → left ≤ right → right < 0 → 0 ≤ eps → eps ≤ eps0 →
      IsDoubleNullSolution 3 Λ D Ω r φ →
      IsDoubleNullSolution 3 Λ DE ΩE rE φE →
      (∀ x ∈ Icc left right, (x,0) ∈ D) →
      (∀ x ∈ Icc left right, (x,0) ∈ DE) →
      (∀ x ∈ Icc left right,
        |r (x,0) - |x| / 2| ≤ A*|x|^(aExp+2) ∧
        |-partialU D r (x,0)-1/2| ≤ A*|x|^(aExp+1) ∧
        abs (partialU D φ (x,0)-c/|x|) ≤ A*|x|^(1-alpha)) →
      (∀ x ∈ Icc left right,
        |partialU DE rE (x,0)-partialU D r (x,0)| ≤ B*eps*|x|^(2-eta)) →
      (∀ x ∈ Icc left right,
        |partialU DE φE (x,0)-(1-eps)*partialU D φ (x,0)| ≤
          B*eps*|x|^(1-alpha-eta)) →
      rE (right,0) = r (right,0) →
      ΩE (right,0) = |right|^(-eps*c^2*(2-eps))*Ω (right,0) →
      ∀ u ∈ Icc left right,
        |Real.log (ΩE (u,0))-Real.log (Ω (u,0))| ≤ Cw*eps*(1+Real.log (1/|u|)) := by
  have hpower : 0 < aExp+1 := lt_of_lt_of_le (by linarith only [halpha2]) hmargin
  obtain ⟨U0,hU0,hU01,eps0,heps0,heps01,HCut⟩ :=
    rm61omega_incomingCutoffs hA hB hpower
  obtain ⟨Cw,hCw,H⟩ := rm61omega_fromSourceRows
    (by linarith only [hA] : 2 ≤ A) hB hc halpha halpha2 hmargin
  refine ⟨U0,hU0,hU01,eps0,heps0,heps01,Cw,hCw,?_⟩
  intro eta heta heta1 hetaGap
  have HE := H eta heta heta1 hetaGap
  intro Λ left right eps D DE Ω r φ ΩE rE φE hleft hab hb he0 hecut hs hsE
    hline hlineE hrows hIncoming hScalar hcornerR hcornerO
  apply HE Λ left right eps D DE Ω r φ ΩE rE φE
    (by linarith only [hleft,hU01]) hab hb he0 (hecut.trans heps01)
    hs hsE hline hlineE _ hIncoming hScalar hcornerR hcornerO
  intro x hx
  have hx0 : x < 0 := hx.2.trans_lt hb
  have hU : 0 < |x| := abs_pos.mpr hx0.ne
  have hUcut : |x| ≤ U0 := by
    rw [abs_of_neg hx0]
    linarith only [hx.1,hleft]
  have hdiff : |-partialU DE rE (x,0)-(-partialU D r (x,0))| ≤
      B*eps*|x|^(2-eta) := by
    simpa only [neg_sub_neg,abs_sub_comm] using hIncoming x hx
  obtain ⟨hd,hdE,_hdup,_hdEup⟩ := HCut |x| eps eta
    (-partialU D r (x,0)) (-partialU DE rE (x,0)) hU hUcut he0 hecut heta1
    (hrows x hx).2.1 hdiff
  exact ⟨(hrows x hx).1,(hrows x hx).2.1,(hrows x hx).2.2,hd,hdE⟩

end CriticalCollapse.Cond
