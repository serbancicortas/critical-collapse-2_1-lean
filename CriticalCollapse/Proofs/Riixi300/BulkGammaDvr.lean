module

public import Mathlib
public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Section4.RegionII
public import CriticalCollapse.Section4.CurveC
public import CriticalCollapse.Section4.VCurve
public import CriticalCollapse.Section4.UCurve
public import CriticalCollapse.Section4.GammaA
public import CriticalCollapse.Section4.DvRA
public import CriticalCollapse.Section4.HasCurveCData
public import CriticalCollapse.Proofs.Riid288.Main
public import CriticalCollapse.Proofs.Rii283.BootstrapAPI

@[expose] public section

namespace CriticalCollapse.Riixi300

open Set MeasureTheory

/-- The Region II bootstrap domain `ℛ^II_{ũ,ṽ}` (arXiv v1 L.1553–1554, RII-MAIN-GAPS §0 L.19):
`{(u', v') ∈ ℛ^II : ũ ≤ u' ≤ u_𝒞(ṽ), v_𝒞(u') ≤ v' ≤ ṽ}`. -/
noncomputable def regionIIBoot (c Λ uIn uTilde vTilde : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ regionII c Λ uIn ∧ uTilde ≤ p.1 ∧ p.1 ≤ uCurve c Λ vTilde ∧ p.2 ≤ vTilde}

/-- For `c ≠ 0`, `Λ < 0`, `u < 0`, `v < 0`, we have `v_𝒞(u) ≤ v ↔ u ≤ u_𝒞(v)`. -/
lemma vCurve_le_iff_le_uCurve {c Λ u v : ℝ} (hc : c ≠ 0) (hΛ : Λ < 0)
    (hu : u < 0) (hv : v < 0) :
    vCurve c Λ u ≤ v ↔ u ≤ uCurve c Λ v := by
  have hc0 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hK : 0 < Riid288.curveK c Λ := Riid288.curveK_pos c hΛ
  rw [Riid288.vCurve_eq hc0, Riid288.uCurve_eq hc0 hΛ]
  have hpow : 0 < c ^ 2 + 2 := by positivity
  have hpinv : 0 < 1 / (c ^ 2 + 2) := by positivity
  have hprod : (c ^ 2 + 2) * (1 / (c ^ 2 + 2)) = 1 := by field_simp
  have h1 : -(Riid288.curveK c Λ * |u| ^ (c ^ 2 + 2)) ≤ v ↔
      |v| ≤ Riid288.curveK c Λ * |u| ^ (c ^ 2 + 2) := by
    rw [abs_of_neg hv]; constructor <;> intro h <;> linarith
  have h2 : u ≤ -((Riid288.curveK c Λ) ^ (-(1 / (c ^ 2 + 2))) * |v| ^ (1 / (c ^ 2 + 2))) ↔
      (Riid288.curveK c Λ) ^ (-(1 / (c ^ 2 + 2))) * |v| ^ (1 / (c ^ 2 + 2)) ≤ |u| := by
    rw [abs_of_neg hu]; constructor <;> intro h <;> linarith
  rw [h1, h2]
  have hmul : (Riid288.curveK c Λ) ^ (-(1 / (c ^ 2 + 2))) * |v| ^ (1 / (c ^ 2 + 2)) =
      (|v| / Riid288.curveK c Λ) ^ (1 / (c ^ 2 + 2)) := by
    rw [Real.div_rpow (abs_nonneg v) hK.le, div_eq_mul_inv, Real.rpow_neg hK.le, mul_comm,
      div_eq_mul_inv]
  rw [hmul]
  constructor
  · intro h
    have hd : |v| / Riid288.curveK c Λ ≤ |u| ^ (c ^ 2 + 2) := (div_le_iff₀' hK).2 h
    have hr := Real.rpow_le_rpow (by positivity) hd hpinv.le
    rwa [← Real.rpow_mul (abs_nonneg u), hprod, Real.rpow_one] at hr
  · intro h
    have hr := Real.rpow_le_rpow (by positivity) h hpow.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hpow.ne', Real.rpow_one] at hr
    exact (div_le_iff₀' hK).1 hr

/-- For `c ≠ 0`, `Λ < 0`, `v < 0`, we have `u_𝒞(v) < 0`. -/
lemma uCurve_neg_of_neg {c Λ v : ℝ} (hc : c ≠ 0) (hΛ : Λ < 0) (hv : v < 0) :
    uCurve c Λ v < 0 := by
  have hc0 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hK : 0 < Riid288.curveK c Λ := Riid288.curveK_pos c hΛ
  have hv0 : 0 < |v| := abs_pos.mpr hv.ne
  rw [Riid288.uCurve_eq hc0 hΛ]
  exact neg_neg_of_pos (mul_pos (Real.rpow_pos_of_pos hK _) (Real.rpow_pos_of_pos hv0 _))

/-- For `c ≠ 0`, `Λ < 0`, `u < 0`, we have `v_𝒞(u) < 0`. -/
lemma vCurve_neg_of_neg {c Λ u : ℝ} (hc : c ≠ 0) (hΛ : Λ < 0) (hu : u < 0) :
    vCurve c Λ u < 0 := by
  have hc0 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hK : 0 < Riid288.curveK c Λ := Riid288.curveK_pos c hΛ
  have hu0 : 0 < |u| := abs_pos.mpr hu.ne
  rw [Riid288.vCurve_eq hc0]
  exact neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos hu0 _))

/-- Every point of `u' ∈ [u, u_𝒞(v)]`, `v' ∈ [v_𝒞(u'), v]` lies in `regionIIBoot`. -/
lemma mem_regionIIBoot_of_segment {c Λ uIn uTilde vTilde u v u' v' : ℝ}
    (hc : c ≠ 0) (hΛ : Λ < 0) (hvT : vTilde < 0)
    (huv : (u, v) ∈ regionIIBoot c Λ uIn uTilde vTilde)
    (hu' : u' ∈ Icc u (uCurve c Λ v)) (hv' : v' ∈ Icc (vCurve c Λ u') v) :
    (u', v') ∈ regionIIBoot c Λ uIn uTilde vTilde := by
  have hv_neg : v < 0 := huv.1.2.2.2
  have huC_neg : uCurve c Λ v < 0 := uCurve_neg_of_neg hc hΛ hv_neg
  have hu'_neg : u' < 0 := hu'.2.trans_lt huC_neg
  have hv'_neg : v' < 0 := hv'.2.trans_lt hv_neg
  have hmem_vC : vCurve c Λ u' ≤ v' := hv'.1
  have huIn' : uIn ≤ u' := huv.1.1.trans hu'.1
  have huTilde' : uTilde ≤ u' := huv.2.1.trans hu'.1
  have huCv : uCurve c Λ v ≤ uCurve c Λ vTilde := by
    have hmem : vCurve c Λ (uCurve c Λ v) ≤ vTilde := by
      rw [Riid288.vCurve_uCurve (sq_pos_of_ne_zero hc) hΛ hv_neg]
      exact huv.2.2.2
    exact (vCurve_le_iff_le_uCurve hc hΛ huC_neg hvT).1 hmem
  have hv_rII : -((4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) * |u'| ^ (1 + alphaC c / c ^ 2)) ≤ v' := by
    change vCurve c Λ u' ≤ v'
    exact hmem_vC
  exact ⟨⟨huIn', hu'_neg, hv_rII, hv'_neg⟩, huTilde', hu'.2.trans huCv,
    hv'.2.trans huv.2.2.2⟩

/-- Exact evaluation and upper bound for `∫ v' in a..b, |v'| ^ (-q)` when `0 < q < 1`
and `a ≤ b < 0`. -/
lemma integral_abs_rpow_neg_le {q a b : ℝ} (_hq0 : 0 < q) (hq1 : q < 1)
    (hab : a ≤ b) (hb : b < 0) :
    ∫ v' in a..b, |v'| ^ (-q) = (|a| ^ (1 - q) - |b| ^ (1 - q)) / (1 - q) ∧
    ∫ v' in a..b, |v'| ^ (-q) ≤ |a| ^ (1 - q) / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  let F : ℝ → ℝ := fun t => -((-t) ^ (1 - q)) / (1 - q)
  have hc : ContinuousOn (fun v' : ℝ => |v'| ^ (-q)) (Icc a b) := by
    intro v' hv'
    have hvn : v' ≠ 0 := (hv'.2.trans_lt hb).ne
    exact (continuous_abs.continuousAt.rpow_const
      (Or.inl (abs_ne_zero.mpr hvn))).continuousWithinAt
  have hd : ∀ v' ∈ Icc a b, HasDerivAt F (|v'| ^ (-q)) v' := by
    intro v' hv'
    have hvneg : v' < 0 := hv'.2.trans_lt hb
    have hpos : 0 < -v' := neg_pos.mpr hvneg
    have hd1 : HasDerivAt (fun t : ℝ => (-t) ^ (1 - q))
        (-1 * (1 - q) * (-v') ^ ((1 - q) - 1)) v' :=
      ((hasDerivAt_id v').neg).rpow_const (Or.inl hpos.ne')
    convert hd1.neg.div_const (1 - q) using 1
    rw [abs_of_neg hvneg]
    have he : (1 - q) - 1 = -q := by ring
    rw [he]
    field_simp [h1q.ne']
  have heq : ∫ v' in a..b, |v'| ^ (-q) = F b - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v' hv' => hd v' (by simpa [uIcc_of_le hab] using hv'))
      (hc.intervalIntegrable_of_Icc hab)
  have ha_neg : a < 0 := hab.trans_lt hb
  have hFa : F a = -(|a| ^ (1 - q)) / (1 - q) := by dsimp [F]; rw [abs_of_neg ha_neg]
  have hFb : F b = -(|b| ^ (1 - q)) / (1 - q) := by dsimp [F]; rw [abs_of_neg hb]
  have heval : ∫ v' in a..b, |v'| ^ (-q) = (|a| ^ (1 - q) - |b| ^ (1 - q)) / (1 - q) := by
    rw [heq, hFb, hFa]; ring
  refine ⟨heval, ?_⟩
  rw [heval]
  have hbn : 0 ≤ |b| ^ (1 - q) := Real.rpow_nonneg (abs_nonneg b) _
  exact div_le_div_of_nonneg_right (by linarith) h1q.le

/-- Exact evaluation and upper bound for `∫ u' in a..b, |u'| ^ p` when `0 < p`
and `a ≤ b < 0`. -/
lemma integral_abs_rpow_pos_le {p a b : ℝ} (hp : 0 < p) (hab : a ≤ b) (hb : b < 0) :
    ∫ u' in a..b, |u'| ^ p ≤ |a| ^ (p + 1) / (p + 1) := by
  have hp1 : 0 < p + 1 := by linarith
  let F : ℝ → ℝ := fun t => -((-t) ^ (p + 1)) / (p + 1)
  have hc : ContinuousOn (fun u' : ℝ => |u'| ^ p) (Icc a b) :=
    (continuous_abs.rpow_const (fun _ => Or.inr hp.le)).continuousOn
  have hd : ∀ u' ∈ Icc a b, HasDerivAt F (|u'| ^ p) u' := by
    intro u' hu'
    have huneg : u' < 0 := hu'.2.trans_lt hb
    have hpos : 0 < -u' := neg_pos.mpr huneg
    have hd1 : HasDerivAt (fun t : ℝ => (-t) ^ (p + 1))
        (-1 * (p + 1) * (-u') ^ ((p + 1) - 1)) u' :=
      ((hasDerivAt_id u').neg).rpow_const (Or.inl hpos.ne')
    convert hd1.neg.div_const (p + 1) using 1
    rw [abs_of_neg huneg, add_sub_cancel_right]
    field_simp [hp1.ne']
  have heq : ∫ u' in a..b, |u'| ^ p = F b - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u' hu' => hd u' (by simpa [uIcc_of_le hab] using hu'))
      (hc.intervalIntegrable_of_Icc hab)
  have ha_neg : a < 0 := hab.trans_lt hb
  have hFa : F a = -(|a| ^ (p + 1)) / (p + 1) := by dsimp [F]; rw [abs_of_neg ha_neg]
  have hFb : F b = -(|b| ^ (p + 1)) / (p + 1) := by dsimp [F]; rw [abs_of_neg hb]
  rw [heq, hFb, hFa]
  have hbn : 0 ≤ |b| ^ (p + 1) := Real.rpow_nonneg (abs_nonneg b) _
  calc
    -|b| ^ (p + 1) / (p + 1) - -|a| ^ (p + 1) / (p + 1)
        = (|a| ^ (p + 1) - |b| ^ (p + 1)) / (p + 1) := by ring
    _ ≤ |a| ^ (p + 1) / (p + 1) := div_le_div_of_nonneg_right (by linarith) hp1.le

/-- Continuity of the vertical integral `u' ↦ ∫ v' in v_𝒞(u')..v, f (u', v')` on
`[u, u_𝒞(v)]` for any function `f` continuous on `regionIIBoot`. -/
lemma continuousOn_vertical_integral_boot {c Λ uIn uTilde vTilde u v : ℝ}
    (hc : c ≠ 0) (hΛ : Λ < 0) (hvT : vTilde < 0)
    (huv : (u, v) ∈ regionIIBoot c Λ uIn uTilde vTilde)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (regionIIBoot c Λ uIn uTilde vTilde)) :
    ContinuousOn (fun u' => ∫ v' in vCurve c Λ u'..v, f (u', v'))
      (Icc u (uCurve c Λ v)) := by
  have hv_neg : v < 0 := huv.1.2.2.2
  have huC_neg : uCurve c Λ v < 0 := uCurve_neg_of_neg hc hΛ hv_neg
  have hu_le_uC : u ≤ uCurve c Λ v := by
    have hu_neg : u < 0 := huv.1.2.1
    have hvc : vCurve c Λ u ≤ v := by
      change -((4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) * |u| ^ (1 + alphaC c / c ^ 2)) ≤ v
      exact huv.1.2.2.1
    exact (vCurve_le_iff_le_uCurve hc hΛ hu_neg hv_neg).1 hvc
  let cu : ℝ → ℝ := fun u' => max u (min u' (uCurve c Λ v))
  have hcu : Continuous cu := continuous_const.max (continuous_id.min continuous_const)
  have hcuI : ∀ u', cu u' ∈ Icc u (uCurve c Λ v) := fun u' =>
    ⟨le_max_left _ _, max_le hu_le_uC (min_le_right _ _)⟩
  have hvc_cont : Continuous (vCurve c Λ) := by
    unfold vCurve
    exact (continuous_const.mul ((continuous_abs).rpow_const (fun _ => Or.inr (by
      rw [Riid288.one_add_alphaC_div_sq (sq_pos_of_ne_zero hc)]; positivity)))).neg
  let cv : ℝ × ℝ → ℝ := fun q => max (vCurve c Λ (cu q.1)) (min q.2 v)
  have hcv : Continuous cv := (hvc_cont.comp (hcu.comp continuous_fst)).max
    (continuous_snd.min continuous_const)
  have hcvI : ∀ q : ℝ × ℝ, cv q ∈ Icc (vCurve c Λ (cu q.1)) v := by
    intro q
    have hcu_neg : cu q.1 < 0 := (hcuI q.1).2.trans_lt huC_neg
    have hvle : vCurve c Λ (cu q.1) ≤ v :=
      (vCurve_le_iff_le_uCurve hc hΛ hcu_neg hv_neg).2 (hcuI q.1).2
    exact ⟨le_max_left _ _, max_le hvle (min_le_right _ _)⟩
  let P : ℝ × ℝ → ℝ × ℝ := fun q => (cu q.1, cv q)
  have hP : Continuous P := (hcu.comp continuous_fst).prodMk hcv
  have hPm : ∀ q, P q ∈ regionIIBoot c Λ uIn uTilde vTilde := fun q =>
    mem_regionIIBoot_of_segment hc hΛ hvT huv (hcuI q.1) (hcvI q)
  let G : ℝ × ℝ → ℝ := fun q => f (P q)
  have hG : Continuous G := hf.comp_continuous hP hPm
  have hInt1 : Continuous (fun u' => ∫ v' in (0 : ℝ)..v, G (u', v')) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun u' v' => G (u', v')) hG continuous_const
  have hInt2 : Continuous (fun u' => ∫ v' in (0 : ℝ)..vCurve c Λ u', G (u', v')) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun u' v' => G (u', v')) hG hvc_cont
  have hInt : Continuous (fun u' => ∫ v' in vCurve c Λ u'..v, G (u', v')) := by
    have heq : (fun u' => ∫ v' in vCurve c Λ u'..v, G (u', v')) =
        (fun u' => (∫ v' in (0 : ℝ)..v, G (u', v')) -
          ∫ v' in (0 : ℝ)..vCurve c Λ u', G (u', v')) := by
      funext u'
      have hint1 : IntervalIntegrable (fun v' => G (u', v')) volume 0 (vCurve c Λ u') :=
        (hG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun v' => G (u', v')) volume (vCurve c Λ u') v :=
        (hG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      linarith [intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    rw [heq]
    exact hInt1.sub hInt2
  apply hInt.continuousOn.congr
  intro u' hu'
  have hcu_eq : cu u' = u' := by simp only [cu, min_eq_left hu'.2, max_eq_right hu'.1]
  have hu'_neg : u' < 0 := hu'.2.trans_lt huC_neg
  have hvle : vCurve c Λ u' ≤ v := (vCurve_le_iff_le_uCurve hc hΛ hu'_neg hv_neg).2 hu'.2
  apply intervalIntegral.integral_congr
  intro v' hv'
  rw [uIcc_of_le hvle] at hv'
  have hcv_eq : cv (u', v') = v' := by
    dsimp [cv]
    rw [hcu_eq, min_eq_left hv'.2, max_eq_right hv'.1]
  simp only [G, P, hcu_eq, hcv_eq]

/-- Model bulk integral bound (arXiv v1 L.1656):
`∫ u' in u..u_𝒞(v), ∫ v' in v_𝒞(u')..v, |u'|^{c²} |v'|^{-c²} ≤ C_model |u|²`,
with `C_model` depending only on `n` and `|Λ|`. -/
lemma bulk_model_integral_le {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u v : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hp : (u, v) ∈ regionII c Λ uIn) (hu1 : |u| ≤ 1) :
    let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
    let K : ℝ := (4 : ℝ) ^ (-2 - 1 / (2 * q)) * |Λ| ^ (1 / q)
    let C_model : ℝ := K ^ (1 - q) / ((1 - q) * (3 - q ^ 2))
    (∫ u' in u..uCurve c Λ v, ∫ v' in vCurve c Λ u'..v, |u'| ^ (c ^ 2) * |v'| ^ (-c ^ 2)) ≤
      C_model * |u| ^ 2 := by
  intro q K C_model
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : 0 < q := by dsimp [q]; exact div_pos (by linarith) (by linarith)
  have hq1 : q < 1 := by dsimp [q]; exact (div_lt_one (by linarith)).2 (by linarith)
  have hc0 : 0 < c ^ 2 := hc ▸ hq0
  have hcn : c ≠ 0 := by intro h; simp [h] at hc0
  have hKeq : Riid288.curveK c Λ = K := by
    unfold Riid288.curveK zC
    rw [hc]
  have hKpos : 0 < K := hKeq ▸ Riid288.curveK_pos c hΛ
  have hu_neg : u < 0 := hp.2.1
  have hv_neg : v < 0 := hp.2.2.2
  have huC_neg : uCurve c Λ v < 0 := uCurve_neg_of_neg hcn hΛ hv_neg
  have hu_le_uC : u ≤ uCurve c Λ v := by
    have hvc : vCurve c Λ u ≤ v := by
      change -((4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) * |u| ^ (1 + alphaC c / c ^ 2)) ≤ v
      exact hp.2.2.1
    exact (vCurve_le_iff_le_uCurve hcn hΛ hu_neg hv_neg).1 hvc
  have h_inner_le : ∀ u' ∈ Icc u (uCurve c Λ v),
      (∫ v' in vCurve c Λ u'..v, |u'| ^ (c ^ 2) * |v'| ^ (-c ^ 2)) ≤
        (K ^ (1 - q) / (1 - q)) * |u'| ^ (2 - q ^ 2) := by
    intro u' hu'
    have hu'_neg : u' < 0 := hu'.2.trans_lt huC_neg
    have hvc_le : vCurve c Λ u' ≤ v := (vCurve_le_iff_le_uCurve hcn hΛ hu'_neg hv_neg).2 hu'.2
    rw [intervalIntegral.integral_const_mul, hc]
    have hvi := (integral_abs_rpow_neg_le hq0 hq1 hvc_le hv_neg).2
    have hm := mul_le_mul_of_nonneg_left hvi (Real.rpow_nonneg (abs_nonneg u') q)
    have hvc_abs : |vCurve c Λ u'| = K * |u'| ^ (q + 2) := by
      rw [Riid288.vCurve_eq hc0, hKeq, hc, abs_neg, abs_of_nonneg (by positivity)]
    have hrpow : |vCurve c Λ u'| ^ (1 - q) = K ^ (1 - q) * |u'| ^ ((q + 2) * (1 - q)) := by
      rw [hvc_abs, Real.mul_rpow hKpos.le (Real.rpow_nonneg (abs_nonneg u') _),
        ← Real.rpow_mul (abs_nonneg u')]
    have hpow_add : |u'| ^ q * |u'| ^ ((q + 2) * (1 - q)) = |u'| ^ (2 - q ^ 2) := by
      have hu'_pos : 0 < |u'| := abs_pos.mpr hu'_neg.ne
      rw [← Real.rpow_add hu'_pos]
      congr 1
      ring
    calc
      |u'| ^ q * ∫ v' in vCurve c Λ u'..v, |v'| ^ (-q)
          ≤ |u'| ^ q * (|vCurve c Λ u'| ^ (1 - q) / (1 - q)) := hm
      _ = (K ^ (1 - q) / (1 - q)) * (|u'| ^ q * |u'| ^ ((q + 2) * (1 - q))) := by
          rw [hrpow]; ring
      _ = (K ^ (1 - q) / (1 - q)) * |u'| ^ (2 - q ^ 2) := by rw [hpow_add]
  -- Continuity and integrability of the outer integrand
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h_inner_eq : ∀ u' ∈ Icc u (uCurve c Λ v),
      (∫ v' in vCurve c Λ u'..v, |u'| ^ (c ^ 2) * |v'| ^ (-c ^ 2)) =
        |u'| ^ q * ((|vCurve c Λ u'| ^ (1 - q) - |v| ^ (1 - q)) / (1 - q)) := by
    intro u' hu'
    have hu'_neg : u' < 0 := hu'.2.trans_lt huC_neg
    have hvc_le : vCurve c Λ u' ≤ v := (vCurve_le_iff_le_uCurve hcn hΛ hu'_neg hv_neg).2 hu'.2
    rw [intervalIntegral.integral_const_mul, hc, (integral_abs_rpow_neg_le hq0 hq1 hvc_le hv_neg).1]
  have hvc_cont : Continuous (vCurve c Λ) := by
    unfold vCurve
    exact (continuous_const.mul ((continuous_abs).rpow_const (fun _ => Or.inr (by
      rw [Riid288.one_add_alphaC_div_sq hc0]; positivity)))).neg
  have hcont_rhs : ContinuousOn
      (fun u' : ℝ => |u'| ^ q * ((|vCurve c Λ u'| ^ (1 - q) - |v| ^ (1 - q)) / (1 - q)))
      (Icc u (uCurve c Λ v)) := by
    have h1 : Continuous (fun u' : ℝ => |u'| ^ q) :=
      continuous_abs.rpow_const (fun _ => Or.inr hq0.le)
    have h2 : Continuous (fun u' : ℝ => |vCurve c Λ u'| ^ (1 - q)) :=
      (continuous_abs.comp hvc_cont).rpow_const (fun _ => Or.inr h1q.le)
    exact (h1.mul ((h2.sub continuous_const).div_const _)).continuousOn
  have hint_lhs : IntervalIntegrable
      (fun u' => ∫ v' in vCurve c Λ u'..v, |u'| ^ (c ^ 2) * |v'| ^ (-c ^ 2))
      volume u (uCurve c Λ v) := by
    exact (hcont_rhs.congr (fun u' hu' => h_inner_eq u' hu')).intervalIntegrable_of_Icc hu_le_uC
  have h2q : 0 < 2 - q ^ 2 := by nlinarith
  have hcont_bound : ContinuousOn (fun u' : ℝ => (K ^ (1 - q) / (1 - q)) * |u'| ^ (2 - q ^ 2))
      (Icc u (uCurve c Λ v)) :=
    (continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr h2q.le))).continuousOn
  have hint_rhs : IntervalIntegrable
      (fun u' => (K ^ (1 - q) / (1 - q)) * |u'| ^ (2 - q ^ 2)) volume u (uCurve c Λ v) :=
    hcont_bound.intervalIntegrable_of_Icc hu_le_uC
  have hmono := intervalIntegral.integral_mono_on hu_le_uC hint_lhs hint_rhs h_inner_le
  rw [intervalIntegral.integral_const_mul] at hmono
  have hou := integral_abs_rpow_pos_le h2q hu_le_uC huC_neg
  have h3q : 0 < 3 - q ^ 2 := by nlinarith
  have hm2 : (K ^ (1 - q) / (1 - q)) * ∫ u' in u..uCurve c Λ v, |u'| ^ (2 - q ^ 2) ≤
      (K ^ (1 - q) / (1 - q)) * (|u| ^ (2 - q ^ 2 + 1) / (2 - q ^ 2 + 1)) :=
    mul_le_mul_of_nonneg_left hou (by positivity)
  have hexp_eq : 2 - q ^ 2 + 1 = 3 - q ^ 2 := by ring
  rw [hexp_eq] at hm2
  have hu_pos : 0 < |u| := abs_pos.mpr hu_neg.ne
  have h2le3 : (2 : ℝ) ≤ 3 - q ^ 2 := by nlinarith
  have hrpow_le : |u| ^ (3 - q ^ 2) ≤ |u| ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hu_pos hu1 h2le3
  have hrpow_two : |u| ^ (2 : ℝ) = |u| ^ 2 := Real.rpow_natCast |u| 2
  rw [hrpow_two] at hrpow_le
  calc
    (∫ u' in u..uCurve c Λ v, ∫ v' in vCurve c Λ u'..v, |u'| ^ (c ^ 2) * |v'| ^ (-c ^ 2))
        ≤ (K ^ (1 - q) / (1 - q)) * (|u| ^ (3 - q ^ 2) / (3 - q ^ 2)) := hmono.trans hm2
    _ = C_model * |u| ^ (3 - q ^ 2) := by
        dsimp [C_model]
        field_simp [h1q.ne', h3q.ne']
    _ ≤ C_model * |u| ^ 2 := mul_le_mul_of_nonneg_left hrpow_le
        (by dsimp [C_model]; exact div_nonneg (Real.rpow_nonneg hKpos.le _) (mul_pos h1q h3q).le)

/-- Graph node `P:bound-on-j-lemma#bulk-gamma-dvr` (arXiv v1 L.1655–1656), conditional on
`P:main-proposition-region-ii#preliminary-bounds-II` (`hPrelimII`):
on the Region II bootstrap domain `ℛ^II_{ũ,ṽ}`, for `|u_in|` sufficiently small in terms of
`n, |Λ|`, we have
`∬_{ℛ^II_{u,v}} γ ∂_v r du' dv' ≤ C ∫_u^{u_𝒞(v)} ∫_{v_𝒞(u')}^v |u'|^{c²} |v'|^{-c²} dv' du' ≤ C² |u|²`
(and in fact `≤ C |u|²` with a single constant `C(n, |Λ|, CP)` independent of `(ũ, ṽ)`). -/
theorem bulkGammaDvr_of_inputs (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ)
    (hPrelimII : ∃ UP > 0, ∃ CP > 0,
      ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-UP) 0, ∀ D : Set (ℝ × ℝ), ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      ∀ uTilde vTilde : ℝ, (uTilde, vTilde) ∈ regionII c Λ uIn →
      regionIIBoot c Λ uIn uTilde vTilde ⊆ D →
      IsDoubleNullSolution 2 Λ D Ω2 r φ →
      HasCurveCData c Λ uIn D A Ω2 r φ →
      (∀ p ∈ regionIIBoot c Λ uIn uTilde vTilde,
        |Ω2 p / partialV D r p - gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) *
            (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      ∀ p ∈ regionIIBoot c Λ uIn uTilde vTilde,
        CP⁻¹ * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ≤ Ω2 p / partialV D r p ∧
        Ω2 p / partialV D r p ≤ CP * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        CP⁻¹ * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) ≤ partialV D r p ∧
        partialV D r p ≤ CP * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) ∧
        CP⁻¹ * (|p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2)) ≤ Ω2 p ∧
        Ω2 p ≤ CP * (|p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2)) ∧
        |r p - -p.1 / 2| ≤ CP * |p.1| ^ (c ^ 2 + 2) ∧
        |partialU D r p + 1 / 2| ≤ CP * |p.1| ^ 2) :
    ∃ U > 0, ∃ C > 0,
      ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ D : Set (ℝ × ℝ), ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      ∀ uTilde vTilde : ℝ, (uTilde, vTilde) ∈ regionII c Λ uIn →
      regionIIBoot c Λ uIn uTilde vTilde ⊆ D →
      IsDoubleNullSolution 2 Λ D Ω2 r φ →
      HasCurveCData c Λ uIn D A Ω2 r φ →
      (∀ p ∈ regionIIBoot c Λ uIn uTilde vTilde,
        |Ω2 p / partialV D r p - gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) *
            (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      ∀ p ∈ regionIIBoot c Λ uIn uTilde vTilde,
        let γ := fun q => Ω2 q / partialV D r q
        (∫ u' in p.1..uCurve c Λ p.2, ∫ v' in vCurve c Λ u'..p.2,
          γ (u', v') * partialV D r (u', v')) ≤
          C * (∫ u' in p.1..uCurve c Λ p.2, ∫ v' in vCurve c Λ u'..p.2,
            |u'| ^ (c ^ 2) * |v'| ^ (-c ^ 2)) ∧
        (∫ u' in p.1..uCurve c Λ p.2, ∫ v' in vCurve c Λ u'..p.2,
          |u'| ^ (c ^ 2) * |v'| ^ (-c ^ 2)) ≤ C * |p.1| ^ 2 := by
  obtain ⟨UP, hUP, CP, hCP, hP⟩ := hPrelimII
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  let K : ℝ := (4 : ℝ) ^ (-2 - 1 / (2 * q)) * |Λ| ^ (1 / q)
  let C_model : ℝ := K ^ (1 - q) / ((1 - q) * (3 - q ^ 2))
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : 0 < q := by dsimp [q]; exact div_pos (by linarith) (by linarith)
  have hq1 : q < 1 := by dsimp [q]; exact (div_lt_one (by linarith)).2 (by linarith)
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hCm_pos : 0 < C_model := by
    dsimp [C_model]
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    have h3q : 0 < 3 - q ^ 2 := by nlinarith
    exact div_pos (Real.rpow_pos_of_pos hKpos _) (mul_pos h1q h3q)
  let U := min UP 1
  let C := max CP C_model
  refine ⟨U, lt_min hUP one_pos, C, lt_max_of_lt_left hCP, ?_⟩
  intro c hc uIn huIn D Ω2 r φ uTilde vTilde hTilde hSub hSol hData hBoot p hp
  have huInP : uIn ∈ Ico (-UP) 0 :=
    ⟨by linarith [huIn.1, min_le_left UP 1], huIn.2⟩
  have hBounds := hP c hc uIn huInP D Ω2 r φ uTilde vTilde hTilde hSub hSol hData hBoot
  have hc0 : 0 < c ^ 2 := hc ▸ hq0
  have hcn : c ≠ 0 := by intro h; simp [h] at hc0
  have hu_neg : p.1 < 0 := hp.1.2.1
  have hv_neg : p.2 < 0 := hp.1.2.2.2
  have hvT_neg : vTilde < 0 := hTilde.2.2.2
  have hu1 : |p.1| ≤ 1 := by
    rw [abs_of_neg hu_neg]
    have hU1 : U ≤ 1 := min_le_right UP 1
    linarith [hp.1.1, huIn.1, hU1]
  have hu_le_uC : p.1 ≤ uCurve c Λ p.2 := by
    have hvc : vCurve c Λ p.1 ≤ p.2 := by
      change -((4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) * |p.1| ^ (1 + alphaC c / c ^ 2)) ≤ p.2
      exact hp.1.2.2.1
    exact (vCurve_le_iff_le_uCurve hcn hΛ hu_neg hv_neg).1 hvc
  have huC_neg : uCurve c Λ p.2 < 0 := uCurve_neg_of_neg hcn hΛ hv_neg
  have hΩ_cont : ContinuousOn Ω2 (regionIIBoot c Λ uIn uTilde vTilde) :=
    (hSol.2.2.1.continuousOn).mono hSub
  have hModel_cont : ContinuousOn (fun q : ℝ × ℝ => |q.1| ^ (c ^ 2) * |q.2| ^ (-c ^ 2))
      (regionIIBoot c Λ uIn uTilde vTilde) := by
    intro w hw
    have hw_neg : w.2 < 0 := hw.1.2.2.2
    have h1 : ContinuousAt (fun x : ℝ × ℝ => |x.1| ^ (c ^ 2)) w :=
      (continuous_abs.comp continuous_fst).continuousAt.rpow_const (Or.inr hc0.le)
    have h2 : ContinuousAt (fun x : ℝ × ℝ => |x.2| ^ (-c ^ 2)) w :=
      (continuous_abs.comp continuous_snd).continuousAt.rpow_const
        (Or.inl (abs_ne_zero.mpr hw_neg.ne))
    exact (h1.mul h2).continuousWithinAt
  have hLHS_outer_int : IntervalIntegrable
      (fun u' => ∫ v' in vCurve c Λ u'..p.2,
        (Ω2 (u', v') / partialV D r (u', v')) * partialV D r (u', v'))
      volume p.1 (uCurve c Λ p.2) := by
    have hcont := continuousOn_vertical_integral_boot hcn hΛ hvT_neg hp hΩ_cont
    have hcongr : EqOn
        (fun u' => ∫ v' in vCurve c Λ u'..p.2,
          (Ω2 (u', v') / partialV D r (u', v')) * partialV D r (u', v'))
        (fun u' => ∫ v' in vCurve c Λ u'..p.2, Ω2 (u', v'))
        (Icc p.1 (uCurve c Λ p.2)) := by
      intro u' hu'
      have hu'_neg : u' < 0 := hu'.2.trans_lt huC_neg
      have hvc_le : vCurve c Λ u' ≤ p.2 := (vCurve_le_iff_le_uCurve hcn hΛ hu'_neg hv_neg).2 hu'.2
      apply intervalIntegral.integral_congr
      intro v' hv'
      rw [uIcc_of_le hvc_le] at hv'
      have hmem := mem_regionIIBoot_of_segment hcn hΛ hvT_neg hp hu' hv'
      have hdvr_pos : 0 < partialV D r (u', v') := by
        have h1 := (hBounds (u', v') hmem).2.2.1
        have hpos : 0 < CP⁻¹ * (1 + |u'| ^ (c ^ 2 + 2) * |v'| ^ (-c ^ 2)) := by positivity
        exact hpos.trans_le h1
      change Ω2 (u', v') / partialV D r (u', v') * partialV D r (u', v') = Ω2 (u', v')
      exact div_mul_cancel₀ _ hdvr_pos.ne'
    exact (hcont.congr hcongr).intervalIntegrable_of_Icc hu_le_uC
  have hRHS_outer_int : IntervalIntegrable
      (fun u' => CP * ∫ v' in vCurve c Λ u'..p.2, |u'| ^ (c ^ 2) * |v'| ^ (-c ^ 2))
      volume p.1 (uCurve c Λ p.2) := by
    have hcont := continuousOn_vertical_integral_boot hcn hΛ hvT_neg hp hModel_cont
    exact (continuousOn_const.mul hcont).intervalIntegrable_of_Icc hu_le_uC
  have hpoint_outer : ∀ u' ∈ Icc p.1 (uCurve c Λ p.2),
      (∫ v' in vCurve c Λ u'..p.2,
        (Ω2 (u', v') / partialV D r (u', v')) * partialV D r (u', v')) ≤
        CP * ∫ v' in vCurve c Λ u'..p.2, |u'| ^ (c ^ 2) * |v'| ^ (-c ^ 2) := by
    intro u' hu'
    have hu'_neg : u' < 0 := hu'.2.trans_lt huC_neg
    have hvc_le : vCurve c Λ u' ≤ p.2 := (vCurve_le_iff_le_uCurve hcn hΛ hu'_neg hv_neg).2 hu'.2
    rw [← intervalIntegral.integral_const_mul]
    have hint1 : IntervalIntegrable
        (fun v' => (Ω2 (u', v') / partialV D r (u', v')) * partialV D r (u', v'))
        volume (vCurve c Λ u') p.2 := by
      have hc1 : ContinuousOn (fun v' => Ω2 (u', v')) (Icc (vCurve c Λ u') p.2) :=
        hΩ_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun v' hv' => mem_regionIIBoot_of_segment hcn hΛ hvT_neg hp hu' hv')
      have hc1' : EqOn
          (fun v' => (Ω2 (u', v') / partialV D r (u', v')) * partialV D r (u', v'))
          (fun v' => Ω2 (u', v'))
          (Icc (vCurve c Λ u') p.2) := by
        intro v' hv'
        have hmem := mem_regionIIBoot_of_segment hcn hΛ hvT_neg hp hu' hv'
        have hdvr_pos : 0 < partialV D r (u', v') :=
          lt_of_lt_of_le (by positivity) (hBounds (u', v') hmem).2.2.1
        change Ω2 (u', v') / partialV D r (u', v') * partialV D r (u', v') = Ω2 (u', v')
        exact div_mul_cancel₀ _ hdvr_pos.ne'
      exact (hc1.congr hc1').intervalIntegrable_of_Icc hvc_le
    have hint2 : IntervalIntegrable
        (fun v' => CP * (|u'| ^ (c ^ 2) * |v'| ^ (-c ^ 2)))
        volume (vCurve c Λ u') p.2 := by
      have hc2 : ContinuousOn (fun v' => CP * (|u'| ^ (c ^ 2) * |v'| ^ (-c ^ 2)))
          (Icc (vCurve c Λ u') p.2) :=
        (continuousOn_const.mul (hModel_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun v' hv' => mem_regionIIBoot_of_segment hcn hΛ hvT_neg hp hu' hv')))
      exact hc2.intervalIntegrable_of_Icc hvc_le
    refine intervalIntegral.integral_mono_on hvc_le hint1 hint2 ?_
    intro v' hv'
    have hmem := mem_regionIIBoot_of_segment hcn hΛ hvT_neg hp hu' hv'
    have hdvr_pos : 0 < partialV D r (u', v') :=
      lt_of_lt_of_le (by positivity) (hBounds (u', v') hmem).2.2.1
    rw [div_mul_cancel₀ _ hdvr_pos.ne']
    exact (hBounds (u', v') hmem).2.2.2.2.2.1
  have h1 := intervalIntegral.integral_mono_on hu_le_uC hLHS_outer_int hRHS_outer_int hpoint_outer
  rw [intervalIntegral.integral_const_mul] at h1
  have h2 := bulk_model_integral_le hn hc hΛ hp.1 hu1
  have hModel_nonneg : 0 ≤ ∫ u' in p.1..uCurve c Λ p.2,
      ∫ v' in vCurve c Λ u'..p.2, |u'| ^ (c ^ 2) * |v'| ^ (-c ^ 2) := by
    apply intervalIntegral.integral_nonneg hu_le_uC
    intro u' hu'
    have hu'_neg : u' < 0 := hu'.2.trans_lt huC_neg
    have hvc_le : vCurve c Λ u' ≤ p.2 := (vCurve_le_iff_le_uCurve hcn hΛ hu'_neg hv_neg).2 hu'.2
    apply intervalIntegral.integral_nonneg hvc_le
    intro v' _
    positivity
  refine ⟨?_, ?_⟩
  · calc
      _ ≤ CP * ∫ u' in p.1..uCurve c Λ p.2,
          ∫ v' in vCurve c Λ u'..p.2, |u'| ^ (c ^ 2) * |v'| ^ (-c ^ 2) := h1
      _ ≤ C * ∫ u' in p.1..uCurve c Λ p.2,
          ∫ v' in vCurve c Λ u'..p.2, |u'| ^ (c ^ 2) * |v'| ^ (-c ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_left CP C_model) hModel_nonneg
  · calc
      _ ≤ C_model * |p.1| ^ 2 := h2
      _ ≤ C * |p.1| ^ 2 := mul_le_mul_of_nonneg_right (le_max_right CP C_model) (sq_nonneg _)

/-- Graph node `P:bound-on-j-lemma#bulk-gamma-dvr` (main-2026-12-04.tex L.1596–1597),
unconditional via `CriticalCollapse.Rii283.preliminaryBoundsII_bootstrapInput`. -/
theorem bulkGammaDvr (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0,
      ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ D : Set (ℝ × ℝ), ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      ∀ uTilde vTilde : ℝ, (uTilde, vTilde) ∈ regionII c Λ uIn →
      regionIIBoot c Λ uIn uTilde vTilde ⊆ D →
      IsDoubleNullSolution 2 Λ D Ω2 r φ →
      HasCurveCData c Λ uIn D A Ω2 r φ →
      (∀ p ∈ regionIIBoot c Λ uIn uTilde vTilde,
        |Ω2 p / partialV D r p - gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) *
            (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      ∀ p ∈ regionIIBoot c Λ uIn uTilde vTilde,
        let γ := fun q => Ω2 q / partialV D r q
        (∫ u' in p.1..uCurve c Λ p.2, ∫ v' in vCurve c Λ u'..p.2,
          γ (u', v') * partialV D r (u', v')) ≤
          C * (∫ u' in p.1..uCurve c Λ p.2, ∫ v' in vCurve c Λ u'..p.2,
            |u'| ^ (c ^ 2) * |v'| ^ (-c ^ 2)) ∧
        (∫ u' in p.1..uCurve c Λ p.2, ∫ v' in vCurve c Λ u'..p.2,
          |u'| ^ (c ^ 2) * |v'| ^ (-c ^ 2)) ≤ C * |p.1| ^ 2 := by
  obtain ⟨UP, hUP, CP, hCP, hP⟩ := Rii283.preliminaryBoundsII_bootstrapInput n hn Λ hΛ A hA
  refine bulkGammaDvr_of_inputs n hn Λ hΛ A ⟨UP, hUP, CP, hCP, ?_⟩
  intro c hc uIn huIn D Ω2 r φ uTilde vTilde hTilde hSub hSol hData hBoot p hp
  have hEq : Rii283.regionIIUVRect c Λ uIn uTilde vTilde = regionIIBoot c Λ uIn uTilde vTilde :=
    Rii283.regionIIUVRect_eq_sourceSet c Λ uIn uTilde vTilde
  rw [← hEq] at hSub hBoot hp
  exact hP c hc uIn huIn D Ω2 r φ uTilde vTilde hTilde hSub hSol hData hBoot p hp

end CriticalCollapse.Riixi300
