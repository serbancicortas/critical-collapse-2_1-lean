module

public import CriticalCollapse.Proofs.Skel.RR_F1_L4_Run
public import CriticalCollapse.Proofs.RrChainC.Tangential
public import CriticalCollapse.Proofs.RrChainC.SeamPowerJacobian

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.Cond

open Set Elem NCData Rrx294 RrChainA RrChainB RrChainC Skel

theorem RR65N_safe (k : Skel.RR65N.Run) {x : Skel.RR65SeamRead}
    (hx : x ∈ Skel.RR65N.footprint k) : Skel.RR65AllowedSeamRead x := by
  obtain ⟨s, _, i, rfl⟩ := hx
  cases Skel.RR65N.ports s i <;> trivial

theorem rr65Gauge_checked : RR65SeamGauge := by
  intro n Λ hn hΛ lo hi hlo Cκ eta hEta z uIn hu eps he c t v N p q H hH J hJ jH jt κ
  let L1 := rrF1L1_source hn hΛ
  let B1 := rr64B1_constructedSourceContract hn hΛ 0 le_rfl
  let sides := (FrontierSIDES.rr64b2Sides_source hn hΛ).choose_spec.2 eta hEta
  let rr := rrP_source hn hΛ hEta.1
  let cap := rr.choose_spec.2.2.choose_spec.2.choose_spec.2.choose_spec.2
  let U2 := min B1.choose sides.choose
  let e2 := min (min B1.choose_spec.2.choose sides.choose_spec.2.choose) (1/3184:ℝ)
  have hU : z.1 ≤ rr.choose :=
    (min_le_left (min rr.choose L1.choose_spec.2.choose) U2).trans (min_le_left _ _)
  have hCut : z.2 ≤ cap.choose :=
    (min_le_left (min cap.choose L1.choose_spec.2.choose_spec.2.choose) e2).trans (min_le_left _ _)
  have huP : uIn ∈ Ico (-rr.choose) 0 := ⟨(neg_le_neg hU).trans hu.1,hu.2⟩
  have heP := he.2.le.trans ((min_le_left _ _).trans hCut)
  have hCap := cap.choose_spec.2 cap.choose cap.choose_spec.1
  have hc := b0c_sq_eq n hn
  have hPars := hCap.2.2.2.2.2.2.2.1 c eps hc he.1 (le_min heP heP)
  obtain ⟨_,_,_,par,_,_,_,_,cone⟩ := hPars
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hq : 0 < q := by dsimp [q]; positivity
  have hqRel : q = 1-c^2 := by dsimp only [q]; rw [hc]; field_simp; ring
  have hdiff : p-q = c^2-(cEps c eps)^2 := by dsimp only [p]; rw [hqRel]; ring
  have hqp : q ≤ p := by
    apply sub_nonneg.mp
    rw [hdiff]
    exact (mul_nonneg he.1.le (sq_nonneg c)).trans par.2.1
  have hp : 0 < p := hq.trans_le hqp
  have hv : v < 0 := vCurveEps_neg c Λ eps t hΛ
    (sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans par.2.2.2.1)) (uEps_neg he.1)
  have hut : uIn ≤ t := by
    have hu1 : -1 ≤ uIn := (neg_le_neg rr.choose_spec.2.1).trans huP.1
    rcases hu1.eq_or_lt with h | h
    · have hE := he.2.trans_le (min_le_right _ _)
      rw [← h] at hE
      norm_num [eps1] at hE
      linarith only [he.1,hE]
    · exact ((bn01_between_iff hu.2 h he.1).mpr (he.2.trans_le (min_le_right _ _))).1.le
  obtain ⟨_,_,_,_,logRange,_⟩ := cone uIn huP
  have logBound := (logRange (t,v) (Or.inr ⟨⟨hut,le_rfl,le_rfl,hv.le⟩,le_rfl⟩)).2.2.1
  have correction := rrF1L4_seamPowerCorrectionBound hq hqp (sub_le_self _ (sq_nonneg _))
    (hdiff.trans_le par.2.2.1) logBound
  have hJp := hlo.trans_le hJ.1
  have hv0 := neg_pos.mpr hv
  have hjH : 0 < jH := mul_pos (Real.exp_pos _) (mul_pos hp (Real.rpow_pos_of_pos hv0 _))
  have hjt : 0 < jt := mul_pos hJp (mul_pos hq (Real.rpow_pos_of_pos hv0 _))
  have hRatio : jH/jt = Real.exp H/J*(p/q)*(-v)^(p-q) := by
    dsimp only [jH,jt]
    rw [show p-q = (p-1)-(q-1) by ring,Real.rpow_sub hv0 (p-1) (q-1)]
    ring
  have hκ : κ = (H-Real.log J)+(Real.log (p/q)+(p-q)*Real.log (|v|)) := by
    dsimp only [κ]
    rw [hRatio, Real.log_mul (mul_ne_zero (div_ne_zero (Real.exp_ne_zero _) hJp.ne')
      (div_ne_zero hp.ne' hq.ne')) (Real.rpow_pos_of_pos hv0 _).ne',
      Real.log_mul (div_ne_zero (Real.exp_ne_zero _) hJp.ne') (div_ne_zero hp.ne' hq.ne'),
      Real.log_div (Real.exp_ne_zero _) hJp.ne', Real.log_exp, Real.log_rpow hv0, abs_of_neg hv]
    ring
  have hLog : |Real.log J| ≤ max |Real.log lo| |Real.log hi| := by
    apply abs_le.mpr
    constructor
    · have hLower := Real.log_le_log hlo hJ.1
      linarith only [hLower, neg_abs_le (Real.log lo),le_max_left |Real.log lo| |Real.log hi|]
    · exact ((Real.log_le_log hJp hJ.2).trans (le_abs_self _)).trans (le_max_right _ _)
  have hBound : |κ| ≤ Cκ := by
    rw [hκ]
    apply (abs_add_le _ _).trans
    apply add_le_add ((abs_sub _ _).trans (add_le_add (abs_le.mpr hH) hLog))
    simpa only [q,one_div,inv_inv] using correction
  refine ⟨hjH,hjt,hBound,fun O hO => ⟨rrF1L4_lapseConstant hjH hjt hO,
    fun j hj u hu' => rrF1L4_tangentialJets hjH hjt hO hu' hj⟩,?_⟩
  intro y
  have hy : y/jt = Real.exp κ*(y/jH) := by
    dsimp only [κ]
    rw [Real.exp_log (div_pos hjH hjt)]
    field_simp
  refine ⟨hy,?_⟩
  rw [hy,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr ((le_abs_self κ).trans hBound)) (abs_nonneg _)

theorem RR_F1_L4_of_skel (hInputs : Skel.RR65N.InputSpec) : Skel.RR_F1_L4_Run :=
  ⟨hInputs, fun k _ hx => RR65N_safe k hx, rr65Gauge_checked⟩

theorem RR_F1_L4_at_CH (h : Skel.RR_F1_L4_Run) : Skel.RR65ReadClause := by
  intro n Λ hn hΛ eta hEta z k u hu eps he x hx
  exact h.2.1 k x hx

end CriticalCollapse.Cond
