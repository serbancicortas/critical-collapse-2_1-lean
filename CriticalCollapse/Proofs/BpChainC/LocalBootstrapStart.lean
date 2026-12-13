module

public import CriticalCollapse.Proofs.BpChainC.BootstrapSet

@[expose] public section
namespace CriticalCollapse.BpChainC.General
open Set Filter Topology

/-- BP-PERT-LOC,: the linear lapse height
bound and normalized energy expansion imply all four strict bootstrap
bounds on one smaller compact rectangle. This is the analytic small-height
step; its fields are supplied by the actual-development theorem. -/
theorem bpPertLoc_bootstrap_start {p : ℕ} {a b sigma C CK lam : ℝ}
    {dv gamma energy : ℝ × ℝ → ℝ} {coneB coneGamma : ℝ → ℝ}
    (hab : a ≤ b) (hb : b < 0) (hsigma : 0 < sigma) (hCK : 0 ≤ CK)
    (hdvc : ContinuousOn dv (Icc a b ×ˢ Icc 0 sigma))
    (hbc : ContinuousOn coneB (Icc a b)) (hgc : ContinuousOn coneGamma (Icc a b))
    (hgp : ∀ u ∈ Icc a b, 0 < coneGamma u)
    (hdv0 : ∀ u ∈ Icc a b, dv (u,0) = (1/2)*Real.exp (-coneB u))
    (hdvp : ∀ q ∈ Icc a b ×ˢ Icc 0 sigma, 0 < dv q)
    (hgrowth : ∀ q ∈ Icc a b ×ˢ Icc 0 sigma, |gamma q-coneGamma q.1| ≤ C*q.2)
    (henergy : ∀ q ∈ Icc a b ×ˢ Icc 0 sigma, ∃ omega : ℝ,
      energy q = lam^2*Real.exp (2*coneB q.1)*q.2^(2*p+1)*((1/((2*p+1 : ℕ) : ℝ))+omega) ∧
      |omega| ≤ CK*q.2) :
    ∃ sigmaPrime ∈ Ioc (0 : ℝ) sigma, ∀ q ∈ Icc a b ×ˢ Icc 0 sigmaPrime,
      0 < dv q ∧ dv q ≤ Real.exp (-coneB q.1) ∧
      |gamma q-coneGamma q.1| ≤ 2*Real.exp (-coneB q.1)*q.2^(1/4 : ℝ)*|q.1| *(coneGamma q.1)^2 ∧
      energy q ≤ 10*lam^2*q.2^(2*p+1)*Real.exp (2*coneB q.1) := by
  let weight := fun u => 2*Real.exp (-coneB u)*|u| *(coneGamma u)^2
  have hwc : ContinuousOn weight (Icc a b) :=
    ((continuousOn_const.mul hbc.neg.rexp).mul continuous_abs.continuousOn).mul (hgc.pow 2)
  obtain ⟨uMin,huMin,hMin⟩ := isCompact_Icc.exists_isMinOn ⟨a,le_rfl,hab⟩ hwc
  let m := weight uMin
  have hm : 0 < m := by
    dsimp [m,weight]
    exact mul_pos (mul_pos (mul_pos (by norm_num) (Real.exp_pos _))
      (abs_pos.mpr (huMin.2.trans_lt hb).ne)) (sq_pos_of_pos (hgp uMin huMin))
  have hpowc : Continuous (fun v : ℝ => C*v^(3/4 : ℝ)) :=
    continuous_const.mul (Real.continuous_rpow_const (by norm_num))
  have hOpen : IsOpen {v : ℝ | C*v^(3/4 : ℝ) < m} := isOpen_lt hpowc continuous_const
  have hzero : (0 : ℝ) ∈ {v : ℝ | C*v^(3/4 : ℝ) < m} := by
    simpa only [mem_ofPred_eq,Real.zero_rpow (by norm_num : (3/4 : ℝ) ≠ 0),mul_zero] using hm
  obtain ⟨eps,heps,hball⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hzero)
  let f : Fin 1 → ℝ × ℝ → ℝ := fun _ => dv
  let g : Fin 1 → ℝ × ℝ → ℝ := fun _ q => Real.exp (-coneB q.1)
  have hbcS := hbc.comp continuous_fst.continuousOn
    (show MapsTo Prod.fst (Icc a b ×ˢ Icc 0 sigma) (Icc a b) from fun _ hq => hq.1)
  obtain ⟨w,hw,hdvBound⟩ := bpPert_finite_gap_extension_on hsigma f g
    (fun _ => hdvc) (fun _ => hbcS.neg.rexp)
    (by intro i u hu; change dv (u,0) < Real.exp (-coneB u); rw [hdv0 u hu]; linarith [Real.exp_pos (-coneB u)])
  let sigmaPrime := min w (min (eps/2) (1/(CK+1)))
  have hsp : 0 < sigmaPrime := lt_min hw.1 (lt_min (by positivity) (by positivity))
  have hsw : sigmaPrime ≤ w := min_le_left _ _
  have hsEps : sigmaPrime ≤ eps/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hsCK : sigmaPrime ≤ 1/(CK+1) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨sigmaPrime,⟨hsp,hsw.trans hw.2⟩,?_⟩
  intro q hq
  have hqS : q ∈ Icc a b ×ˢ Icc 0 sigma := ⟨hq.1,hq.2.1,hq.2.2.trans (hsw.trans hw.2)⟩
  refine ⟨hdvp q hqS,(hdvBound q ⟨hq.1,hq.2.1,hq.2.2.trans hsw⟩ 0).le,?_,?_⟩
  · have hvSmall : C*q.2^(3/4 : ℝ) < m := hball (by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hq.2.1]
      linarith [hq.2.2.trans hsEps])
    have hmin : m ≤ weight q.1 := hMin hq.1
    have hid : q.2^(3/4 : ℝ)*q.2^(1/4 : ℝ) = q.2 := by
      rw [← Real.rpow_add' hq.2.1 (by norm_num : (3/4 : ℝ)+(1/4 : ℝ) ≠ 0)]
      norm_num
    calc
      _ ≤ C*q.2 := hgrowth q hqS
      _ = (C*q.2^(3/4 : ℝ))*q.2^(1/4 : ℝ) := by rw [mul_assoc,hid]
      _ ≤ weight q.1*q.2^(1/4 : ℝ) := mul_le_mul_of_nonneg_right (hvSmall.le.trans hmin) (Real.rpow_nonneg hq.2.1 _)
      _ = _ := by dsimp [weight]; ring
  · obtain ⟨omega,he,hOmega⟩ := henergy q hqS
    have hvCK : CK*q.2 ≤ 1 := by
      have hmul := (le_div_iff₀ (by positivity : 0 < CK+1)).mp (hq.2.2.trans hsCK)
      nlinarith only [hmul,hq.2.1]
    have hcoef : (1/((2*p+1 : ℕ) : ℝ)) ≤ 1 := by
      have hn : (1 : ℝ) ≤ ((2*p+1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2*p+1 by omega)
      simpa only [div_one] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hn
    have hfactor : 0 ≤ lam^2*Real.exp (2*coneB q.1)*q.2^(2*p+1) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (pow_nonneg hq.2.1 _)
    rw [he]
    have hh := mul_le_mul_of_nonneg_left (show (1/((2*p+1 : ℕ) : ℝ))+omega ≤ 10 by
      linarith [le_abs_self omega]) hfactor
    nlinarith only [hh]

end CriticalCollapse.BpChainC.General
