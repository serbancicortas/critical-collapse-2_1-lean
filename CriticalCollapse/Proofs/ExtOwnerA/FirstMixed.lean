module

public import CriticalCollapse.Proofs.Ext.Gronwall
public import CriticalCollapse.Proofs.ExtOwnerA.ScalarIntegral

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set

/-- Graph node P:main-proposition-auxiliary-exterior-region#pointwise-du-phi
(source L2135–2144), zeroth-order analytic step: Gronwall for the actual
mixed-scalar source scale, including the linear-in-V increment. -/
theorem first_mixed_gronwall {g F : ℝ → ℝ} {T x w L P H : ℝ}
    (_hT : 0 ≤ T) (hT1 : T ≤ 1) (hx : 0 < x) (hx1 : x ≤ 1)
    (hw : 0 ≤ w) (hL : 0 ≤ L) (hP : 0 ≤ P) (hH : 0 ≤ H)
    (hg : ContinuousOn g (Icc 0 T)) (hF : ContinuousOn F (Icc 0 T))
    (hint : ∀ V ∈ Icc 0 T, g V-g 0 = ∫ t in 0..V, F t)
    (hbase : |g 0| ≤ H*x^(-1:ℝ))
    (hsource : ∀ t ∈ Icc 0 T, |F t| ≤ L*P*x^(w-1)+L*x^w*|g t|) :
    let Q := (H+L*P)*Real.exp L
    ∀ V ∈ Icc 0 T,
      |g V| ≤ Q*x^(-1:ℝ) ∧
      |g V-g 0| ≤ (L*P+L*Q)*V*x^(w-1) := by
  let Q := (H+L*P)*Real.exp L
  change ∀ V ∈ Icc 0 T, |g V| ≤ Q*x^(-1:ℝ) ∧
    |g V-g 0| ≤ (L*P+L*Q)*V*x^(w-1)
  have hxp : 0 ≤ x^w := Real.rpow_nonneg hx.le _
  have hxw : x^w ≤ 1 := Real.rpow_le_one hx.le hx1 hw
  have hshift : x^(w-1) ≤ x^(-1:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)
  have hprod : x^w*x^(-1:ℝ) = x^(w-1) := by
    rw [← Real.rpow_add hx]; congr 1
  have hgc := hg.norm
  have hineq : ∀ V ∈ Icc 0 T,
      |g V| ≤ (H+L*P)*x^(-1:ℝ)+∫ t in 0..V, (L*x^w)*|g t| := by
    intro V hV
    have hsub : Icc 0 V ⊆ Icc 0 T := Icc_subset_Icc le_rfl hV.2
    have hiF : IntervalIntegrable F MeasureTheory.volume 0 V := (hF.mono hsub).intervalIntegrable_of_Icc hV.1
    have hif : IntervalIntegrable (fun t => L*x^w*|g t|) MeasureTheory.volume 0 V := ((continuousOn_const.mul hgc).mono hsub).intervalIntegrable_of_Icc hV.1
    have hdom : (∫ t in 0..V, |F t|) ≤
        L*P*x^(w-1)*V+∫ t in 0..V, (L*x^w)*|g t| := by
      have hh := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hV.1 hiF.norm
        ((intervalIntegrable_const).add hif)
        (fun t ht => hsource t (hsub ht))
      simpa only [Real.norm_eq_abs,intervalIntegral.integral_add intervalIntegrable_const hif,
        intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm V] using hh
    have hconst : L*P*x^(w-1)*V ≤ L*P*x^(-1:ℝ) := by
      calc
        _ ≤ L*P*x^(w-1)*1 := mul_le_mul_of_nonneg_left (hV.2.trans hT1) (by positivity)
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hshift (mul_nonneg hL hP)
    calc
      |g V| ≤ |g V-g 0|+|g 0| := by
        simpa only [sub_add_cancel] using abs_add_le (g V-g 0) (g 0)
      _ = |∫ t in 0..V, F t|+|g 0| := by rw [hint V hV]
      _ ≤ (∫ t in 0..V, |F t|)+H*x^(-1:ℝ) :=
        add_le_add (by simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (f := F) (μ := MeasureTheory.volume) hV.1) hbase
      _ ≤ _ := by nlinarith [hdom,hconst]
  have hgBound : ∀ V ∈ Icc 0 T, |g V| ≤ Q*x^(-1:ℝ) := by
    intro V hV
    have hh := Ext.gronwall_integral_const hgc (mul_nonneg hL hxp) hineq V hV
    have hLV : L*x^w*(V-0) ≤ L := by
      have hV1 : V ≤ 1 := hV.2.trans hT1
      calc
        _ ≤ L*x^w*1 := mul_le_mul_of_nonneg_left (by linarith : V-0 ≤ 1) (mul_nonneg hL hxp)
        _ ≤ L := by simpa using mul_le_mul_of_nonneg_left hxw hL
    have he := Real.exp_le_exp.mpr hLV
    apply hh.trans
    dsimp only [Q]
    nlinarith [mul_le_mul_of_nonneg_left he
      (show 0 ≤ (H+L*P)*x^(-1:ℝ) by positivity)]
  intro V hV
  refine ⟨hgBound V hV,?_⟩
  rw [hint V hV]
  apply (show |∫ t in 0..V, F t| ≤ ∫ t in 0..V, |F t| from
    by simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f := F) (μ := MeasureTheory.volume) hV.1).trans
  have hsub : Icc 0 V ⊆ Icc 0 T := Icc_subset_Icc le_rfl hV.2
  have hb : ∀ t ∈ Icc 0 V, |F t| ≤ (L*P+L*Q)*x^(w-1) := by
    intro t ht
    apply (hsource t (hsub ht)).trans
    calc
      _ ≤ L*P*x^(w-1)+L*x^w*(Q*x^(-1:ℝ)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hgBound t (hsub ht)) (by positivity : 0 ≤ L*x^w))
      _ = _ := by rw [show L*x^w*(Q*x^(-1:ℝ)) = L*Q*(x^w*x^(-1:ℝ)) by ring,hprod]; ring
  have hh := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hV.1
    ((hF.norm.mono hsub).intervalIntegrable_of_Icc hV.1)
    intervalIntegrable_const hb
  convert hh using 1
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  ring

end CriticalCollapse.ExtOwnerA
