module

public import CriticalCollapse.Proofs.BpChainB.LocalEstimates
public import CriticalCollapse.Proofs.BpChainB.FieldGeometry
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set Filter Topology Model2 MeasureTheory

/-- BP-PERT-LOC consequence,:
the actual lapse quotient is uniformly Lipschitz in the height on a compact
regular rectangle, using within-domain solution derivatives. -/
theorem local_lapse_height_lipschitz {D : Set (ℝ × ℝ)}
    {O r phi : ℝ × ℝ → ℝ} {L a b sigma : ℝ}
    (hs : IsDoubleNullSolution 2 (-L) D O r phi)
    (hv : 0 ≤ sigma) (hK : Icc a b ×ˢ Icc 0 sigma ⊆ D)
    (hrv : ∀ q ∈ Icc a b ×ˢ Icc 0 sigma, partialV D r q ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ Icc a b ×ˢ Icc 0 sigma,
      |renormLapse D O r q-renormLapse D O r (q.1,0)| ≤ C*q.2 := by
  have hg : ContDiffOn ℝ 1 (renormLapse D O r) (Icc a b ×ˢ Icc 0 sigma) :=
    (hs.2.2.1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2) |>.mono hK).div
      ((DoubleNull.contDiffOn_partialV (n := 1)
        (hs.2.2.2.1.of_le (by norm_num)) hs.2.1).mono hK) hrv
  obtain ⟨K,hLip⟩ := hg.exists_lipschitzOnWith (by norm_num)
    ((convex_Icc a b).prod (convex_Icc 0 sigma)) (isCompact_Icc.prod isCompact_Icc)
  refine ⟨(K : ℝ)+1,by positivity,?_⟩
  intro q hq
  have hh := hLip.dist_le_mul q hq (q.1,0) ⟨hq.1,le_rfl,hv⟩
  rw [Real.dist_eq,Prod.dist_eq,dist_self,Real.dist_eq,sub_zero,
    abs_of_nonneg hq.2.1,max_eq_right hq.2.1] at hh
  exact hh.trans (by nlinarith only [hq.2.1])

/-- BP-PERT-LOC consequence,:
a uniform linear height error is dominated by the positive v^(1/4)
bootstrap weight on a sufficiently short strip. The energy coefficient
error can simultaneously be made at most one. -/
theorem local_bootstrap_height_choice {sigma G C m : ℝ}
    (hsigma : 0 < sigma) (hC : 0 ≤ C) (hm : 0 < m) :
    ∃ delta ∈ Ioc 0 sigma, ∀ v ∈ Icc 0 delta,
      G*v ≤ 2*m*v^(1/4 : ℝ) ∧ C*v ≤ 1 := by
  have hc : ContinuousAt (fun v : ℝ => G*v^(3/4 : ℝ)) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 (3/4) (Or.inr (by norm_num)))
  have hzero : G*(0 : ℝ)^(3/4 : ℝ) < m := by
    rw [Real.zero_rpow (by norm_num : (3/4 : ℝ) ≠ 0),mul_zero]; exact hm
  have hn := hc.eventually (gt_mem_nhds hzero)
  obtain ⟨eps,heps,hball⟩ := Metric.mem_nhds_iff.mp hn
  let delta := min sigma (min (eps/2) (1/(C+1)))
  have hd : 0 < delta := by dsimp [delta]; positivity
  refine ⟨delta,⟨hd,min_le_left _ _⟩,?_⟩
  intro v hv
  have hve : v < eps := hv.2.trans_lt
    (((min_le_right sigma _).trans (min_le_left _ _)).trans_lt (by linarith only [heps]))
  have hgm : G*v^(3/4 : ℝ) < m :=
    hball (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hv.1] using hve)
  have hfactor : v^(3/4 : ℝ)*v^(1/4 : ℝ) = v := by
    rw [← Real.rpow_add' hv.1 (by norm_num : (3/4 : ℝ)+1/4 ≠ 0)]
    norm_num
  constructor
  · have hh := mul_le_mul_of_nonneg_right hgm.le (Real.rpow_nonneg hv.1 (1/4 : ℝ))
    rw [mul_assoc,hfactor] at hh
    nlinarith only [hh,mul_nonneg hm.le (Real.rpow_nonneg hv.1 (1/4 : ℝ))]
  · have hvC : v ≤ 1/(C+1) := hv.2.trans
      ((min_le_right sigma _).trans (min_le_right _ _))
    have hh := (le_div_iff₀ (by positivity : 0 < C+1)).mp hvC
    nlinarith only [hh,hv.1]

/-- BP-PERT-LOC consequence,:
compact positive incoming weights have a positive uniform lower bound,
so the proved lapse Lipschitz estimate and energy expansion yield A2' and
A3' simultaneously. This is an analytic consequence, not a node input. -/
theorem local_bootstrap_lapse_energy {p : ℕ} {a b sigma lam G C : ℝ}
    {gl : ℝ × ℝ → ℝ} {g b0 : ℝ → ℝ} {theta omega : ℝ × ℝ → ℝ}
    (hab : a ≤ b) (hb : b < 0) (hsigma : 0 < sigma)
    (hC : 0 ≤ C)
    (hgc : ContinuousOn g (Icc a b)) (hbc : ContinuousOn b0 (Icc a b))
    (hg : ∀ u ∈ Icc a b, 0 < g u)
    (hLip : ∀ q ∈ Icc a b ×ˢ Icc 0 sigma, |gl q-g q.1| ≤ G*q.2)
    (hEnergy : ∀ q ∈ Icc a b ×ˢ Icc 0 sigma,
      (∫ t in (0 : ℝ)..q.2, theta (q.1,t)^2) =
        lam^2*Real.exp (2*b0 q.1)*q.2^(2*p+1)*(1/((2*p+1 : ℕ) : ℝ)+omega q) ∧ |omega q| ≤ C*q.2) :
    ∃ delta ∈ Ioc 0 sigma, ∀ q ∈ Icc a b ×ˢ Icc 0 delta,
      |gl q-g q.1| ≤ 2*Real.exp (-b0 q.1)*q.2^(1/4 : ℝ)*|q.1| *(g q.1)^2 ∧
      (∫ t in (0 : ℝ)..q.2, theta (q.1,t)^2) ≤
        10*lam^2*q.2^(2*p+1)*Real.exp (2*b0 q.1) := by
  let W := fun u : ℝ => Real.exp (-b0 u)*|u| *(g u)^2
  have hWc : ContinuousOn W (Icc a b) := ((hbc.neg.rexp.mul continuousOn_id.abs).mul (hgc.pow 2))
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a,le_rfl,hab⟩ hWc
  have hm : 0 < W u := by
    have hgu := hg u hu
    have huNeg := hu.2.trans_lt hb
    have huAbs : 0 < |u| := abs_pos.mpr huNeg.ne
    dsimp [W]; positivity
  obtain ⟨delta,hd,hv⟩ := local_bootstrap_height_choice (G := G) hsigma hC hm
  refine ⟨delta,hd,?_⟩
  intro q hq
  have hqK : q ∈ Icc a b ×ˢ Icc 0 sigma := ⟨hq.1,hq.2.1,hq.2.2.trans hd.2⟩
  have hv0 := hq.2.1
  have hbounds := hv q.2 hq.2
  have hcoeff := hmin hq.1
  constructor
  · have hh := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ 2*q.2^(1/4 : ℝ) by positivity)
    dsimp only [W] at hh
    nlinarith only [hLip q hqK,hbounds.1,hh]
  · rw [(hEnergy q hqK).1]
    have hw := (le_abs_self (omega q)).trans ((hEnergy q hqK).2.trans hbounds.2)
    have hden : (1 : ℝ) ≤ ((2*p+1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2*p+1 by omega)
    have hbase : 1/((2*p+1 : ℕ) : ℝ) ≤ (1 : ℝ) := (div_le_iff₀ (by positivity)).mpr (by simpa using hden)
    have hh := mul_le_mul_of_nonneg_left (show 1/((2*p+1 : ℕ) : ℝ)+omega q ≤ (10 : ℝ) by linarith only [hw,hbase])
      (show 0 ≤ lam^2*Real.exp (2*b0 q.1)*q.2^(2*p+1) by positivity)
    nlinarith only [hh]

end CriticalCollapse.BpChainB
