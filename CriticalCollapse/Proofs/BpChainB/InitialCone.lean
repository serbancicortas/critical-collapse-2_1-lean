module

public import CriticalCollapse.Proofs.BpChainB.InitialLapse
public import CriticalCollapse.Proofs.BpChainB.RegionEnergy

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory Model2

/-- BP-PERT#initial-data,: source radius
normalization gives the actual outgoing derivative on the closed cone. -/
theorem normalized_cone_dv {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    {L u0 v1 : ℝ} (hs : IsDoubleNullSolution 2 (-L) D O r phi) (hv1 : 0 < v1)
    (hseg : ∀ t ∈ Icc 0 v1, (u0,t) ∈ D)
    (hnorm : ∀ t ∈ Icc 0 v1, r (u0,t) = (t - u0) / 2) :
    ∀ t ∈ Icc 0 v1, partialV D r (u0,t) = 1 / 2 := by
  intro t ht
  have hd := BpTsc.traceV_derivative
    (hs.2.2.2.1.differentiableOn (by norm_num) _ (hseg t ht)) hseg
  have hn : HasDerivWithinAt (fun z => r (u0,z)) (1 / 2) (Icc 0 v1) t :=
    ((((hasDerivAt_id t).sub_const u0).div_const 2).hasDerivWithinAt.congr_of_mem hnorm ht)
  exact (hd.derivWithin (uniqueDiffOn_Icc hv1 t ht)).symm.trans
    (hn.derivWithin (uniqueDiffOn_Icc hv1 t ht))

/-- BP-PERT#initial-data,: the entire outgoing
nonnegative lapse-ratio chain from the actual source cone, its shift, P_lambda,
BG3 and S1/S3. This is the analytic cone argument; full graph predecessor
instantiation and the incoming edge remain separate. -/
theorem bpPert_initialData_outgoing_chain {p : ℕ} (hp : 2 ≤ p)
    {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    {L u0 v v1 A lam epsPrime v0Prime : ℝ} {b gamma s theta0 : ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 (-L) D O r phi)
    (hu0 : u0 < 0) (hv1 : 0 < v1) (hv : v ∈ Icc 0 v1)
    (hseg : ∀ t ∈ Icc 0 v1, (u0,t) ∈ D)
    (hnorm : ∀ t ∈ Icc 0 v1, r (u0,t) = (t - u0) / 2)
    (hA : O (u0,0) = A) (hg : renormLapse D O r (u0,0) = gamma u0)
    (hb : b u0 = 0)
    (hRegion : (u0,v) ∈ perturbationRegion p u0 lam epsPrime v0Prime b gamma s)
    (htheta : ContinuousOn theta0 (Icc 0 v))
    (hshift : ∀ t ∈ Icc 0 v, renormDvPhi D r phi (u0,t) = theta0 t + lam * t ^ p)
    (hBG3 : (∫ t in (0 : ℝ)..v, theta0 t ^ 2 * (1 / 2 : ℝ)) ≤
      10000 * L * v * |u0| * gamma u0)
    (hS1 : 40000 * L * v ^ (3 / 4 : ℝ) + v ^ (1 / 4 : ℝ) * |u0| ^ (1 / (5 * p) : ℝ) ≤ 1)
    (hS3 : 200 * v ^ (1 / 4 : ℝ) * |u0| * A ≤ 1) :
    0 ≤ renormLapse D O r (u0,v) / gamma u0 - 1 ∧
    renormLapse D O r (u0,v) / gamma u0 - 1 ≤
      4 * (∫ t in (0 : ℝ)..v, theta0 t ^ 2 * (1 / 2 : ℝ)) +
        2 * lam ^ 2 * v ^ (2 * p + 1) / (2 * p + 1) ∧
    4 * (∫ t in (0 : ℝ)..v, theta0 t ^ 2 * (1 / 2 : ℝ)) +
        2 * lam ^ 2 * v ^ (2 * p + 1) / (2 * p + 1) ≤ v ^ (1 / 4 : ℝ) * |u0| * gamma u0 := by
  have hdv := normalized_cone_dv hs hv1 hseg hnorm
  have hgpos : 0 < gamma u0 := by
    rw [← hg]
    exact div_pos (hs.2.2.2.2.2.1 _ (hseg 0 ⟨le_rfl,hv1.le⟩)) (by rw [hdv 0 ⟨le_rfl,hv1.le⟩]; norm_num)
  have hgammaA : gamma u0 = 2 * A := by
    rw [← hg]
    change O (u0,0) / partialV D r (u0,0) = 2 * A
    rw [hA,hdv 0 ⟨le_rfl,hv1.le⟩]
    ring
  by_cases hv0 : v = 0
  · subst v
    simp only [intervalIntegral.integral_same, mul_zero, zero_mul,
      zero_pow (by omega : 2 * p + 1 ≠ 0), zero_div, add_zero,
      Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)]
    rw [hg,div_self hgpos.ne',sub_self]
    exact ⟨le_rfl,le_rfl,le_rfl⟩
  have hvp : 0 < v := lt_of_le_of_ne hv.1 (Ne.symm hv0)
  have hsub : Icc 0 v ⊆ Icc 0 v1 := Icc_subset_Icc_right hv.2
  have hsegv := fun t ht => hseg t (hsub ht)
  have hrv : ∀ t ∈ Icc 0 v, 0 < partialV D r (u0,t) := by
    intro t ht
    rw [hdv t (hsub ht)]
    norm_num
  have hr : ∀ t ∈ Icc 0 v, 0 < r (u0,t) := by
    intro t ht
    rw [hnorm t (hsub ht)]
    linarith [ht.1]
  have htl : ContinuousOn (fun t => renormDvPhi D r phi (u0,t)) (Icc 0 v) := by
    have hrc := hs.2.2.2.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hsegv
    have hdvc := (DoubleNull.contDiffOn_partialV (n := 1)
      (hs.2.2.2.1.of_le (by norm_num)) hs.2.1).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn hsegv
    exact (hrc.sqrt.mul ((DoubleNull.contDiffOn_partialV (n := 1) hs.2.2.2.2.1 hs.2.1).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hsegv)).div hdvc (fun t ht => (hrv t ht).ne')
  let energy := ∫ t in (0 : ℝ)..v, renormDvPhi D r phi (u0,t) ^ 2 * partialV D r (u0,t)
  let bound := 4 * (∫ t in (0 : ℝ)..v, theta0 t ^ 2 * (1 / 2 : ℝ)) +
      2 * lam ^ 2 * v ^ (2 * p + 1) / (2 * p + 1)
  have he : energy = ∫ t in (0 : ℝ)..v, renormDvPhi D r phi (u0,t) ^ 2 * (1 / 2 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [hdv t (hsub (by simpa only [uIcc_of_le hv.1] using ht))]
  have henergy : 2 * energy ≤ bound := by
    have hh := bpPert_initialData_shift_energy p hv.1 htheta htl hshift
    have hi : (∫ t in (0 : ℝ)..v, theta0 t ^ 2 * (1 / 2 : ℝ)) = (∫ t in (0 : ℝ)..v, theta0 t ^ 2) * (1 / 2 : ℝ) :=
      intervalIntegral.integral_mul_const _ _
    rw [← he] at hh
    dsimp only [bound]
    rw [hi]
    convert mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2) using 1 <;> ring
  have hP2 := perturbationRegion_P2_energy hp hRegion hgpos.le
  simp only [hb,mul_zero,Real.exp_zero,one_mul] at hP2
  have hU : 0 < |u0| := abs_pos.mpr hu0.ne
  have hUexp : |u0| ^ (1 + 1 / (5 * p) : ℝ) = |u0| * |u0| ^ (1 / (5 * p) : ℝ) := by
    rw [Real.rpow_add hU,Real.rpow_one]
  rw [hUexp] at hP2
  have hden : (0 : ℝ) < 2 * p + 1 := by positivity
  have hden2 : (2 : ℝ) ≤ 2 * p + 1 := by exact_mod_cast (show 2 ≤ 2 * p + 1 by omega)
  have hpoly : 2 * lam ^ 2 * v ^ (2 * p + 1) / (2 * p + 1) ≤ lam ^ 2 * v ^ (2 * p + 1) := by
    apply (div_le_iff₀ hden).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hden2 (show 0 ≤ lam ^ 2 * v ^ (2 * p + 1) by positivity)]
  have hbound : bound ≤ v ^ (1 / 4 : ℝ) * |u0| * gamma u0 := by
    have hS := bpPert_initialData_S1 hvp hU.le hgpos.le hS1
    have hB := mul_le_mul_of_nonneg_left hBG3 (by norm_num : (0 : ℝ) ≤ 4)
    dsimp only [bound]
    calc
      _ ≤ 40000 * L * gamma u0 * v * |u0| + gamma u0 * v ^ (1 / 2 : ℝ) * |u0| * |u0| ^ (1 / (5 * p) : ℝ) := by
        nlinarith only [hB,hpoly,hP2]
      _ ≤ _ := hS
  have htarget : v ^ (1 / 4 : ℝ) * |u0| * gamma u0 ≤ 1 / 100 := by
    rw [hgammaA]
    nlinarith only [hS3]
  have hsmall : energy ≤ 1 := by linarith only [henergy,hbound,htarget]
  obtain ⟨h0,h1⟩ := bpPert_initialData_lapse_ratio hs hv.1 hsegv hr hrv hsmall
  rw [hg] at h0 h1
  exact ⟨h0,h1.trans henergy,hbound⟩

end CriticalCollapse.BpChainB
