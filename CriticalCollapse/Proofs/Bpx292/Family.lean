module

public import CriticalCollapse.Proofs.Chi.Profile
public import CriticalCollapse.Proofs.YClass.Basic
public import CriticalCollapse.Data.FamilyRegularity
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
namespace CriticalCollapse.Bpx292
open Set Filter Topology YClass

/-- BP-FAM, and L.164-191: the exterior perturbation
with the source's fixed exponent `p = 5` and cutoff `ρ_* = v_*/2`. -/
noncomputable def phiLam (φ₀ : ℝ → ℝ) (vStar lam x : ℝ) : ℝ :=
  φ₀ x + lam * Chi.profile 5 (vStar / 2) x

/-- Graph node BP-FAM: the family is precisely the
source integral profile, with no restriction on the real parameter. -/
theorem bpFam (φ₀ : ℝ → ℝ) (vStar lam x : ℝ) :
    phiLam φ₀ vStar lam x = φ₀ x + lam *
      (if vStar / 2 ≤ x then
        (2 : ℝ)^5 * ∫ s in (vStar / 2)..x, (s - vStar / 2)^5 / Real.sqrt s
      else 0) := rfl

/-- Graph node BP-REG, clause C1: classical
regularity holds on the closed data interval, for every real parameter. The
open predecessor B0-DATA is supplied by its source conclusion. -/
theorem bpReg_members_of_inputs {rIn vStar : ℝ} (hv : 0 < vStar)
    (hvr : vStar < 2 * rIn) {φ₀ : ℝ → ℝ}
    (B0_DATA : ContDiffOn ℝ 3 φ₀ (Icc 0 rIn)) (lam : ℝ) :
    ContDiffOn ℝ 3 (phiLam φ₀ vStar lam) (Icc 0 rIn) := by
  have hc : ContDiffOn ℝ 3 (Chi.profile 5 (vStar / 2)) (Icc 0 rIn) :=
    (Chi.profile_contDiffOn_p (by linarith : 0 < vStar / 2)
      (by linarith : vStar / 2 < rIn)).of_le (by norm_num)
  exact B0_DATA.add (contDiffOn_const.mul hc)

/-- Graph node BP-REG: all within-domain
derivatives through order three depend affinely on the parameter. -/
theorem bpReg_derivatives {rIn vStar : ℝ} (hv : 0 < vStar)
    (hvr : vStar < 2 * rIn) {φ₀ : ℝ → ℝ}
    (B0_DATA : ContDiffOn ℝ 3 φ₀ (Icc 0 rIn)) {j : ℕ} (hj : j ≤ 3)
    (lam : ℝ) {x : ℝ} (hx : x ∈ Icc 0 rIn) :
    iteratedDerivWithin j (phiLam φ₀ vStar lam) (Icc 0 rIn) x =
      iteratedDerivWithin j φ₀ (Icc 0 rIn) x +
        lam * iteratedDerivWithin j (Chi.profile 5 (vStar / 2)) (Icc 0 rIn) x := by
  have hr : 0 < rIn := by linarith
  have hc : ContDiffOn ℝ 3 (Chi.profile 5 (vStar / 2)) (Icc 0 rIn) :=
    (Chi.profile_contDiffOn_p (by linarith : 0 < vStar / 2)
      (by linarith : vStar / 2 < rIn)).of_le (by norm_num)
  unfold phiLam
  rw [iteratedDerivWithin_fun_add hx (uniqueDiffOn_Icc hr)
    ((B0_DATA.of_le (by exact_mod_cast hj)) x hx)
    ((contDiffOn_const.mul (hc.of_le (show (j : WithTop ℕ∞) ≤ 3 by exact_mod_cast hj))) x hx)]
  rw [iteratedDerivWithin_const_mul_field]

/-- Graph node BP-REG, clauses C1-C3 stated
directly: closed-interval regularity, the exact uniform C³ bound and the
C²-Lipschitz bound. B0-DATA is the remaining source predecessor. -/
theorem bpReg_of_inputs {rIn vStar eps : ℝ} (hv : 0 < vStar)
    (hvr : vStar < 2 * rIn) (heps : 0 < eps) {φ₀ : ℝ → ℝ}
    (B0_DATA : ContDiffOn ℝ 3 φ₀ (Icc 0 rIn)) :
    (∀ lam ∈ Ico 0 eps, ContDiffOn ℝ 3 (phiLam φ₀ vStar lam) (Icc 0 rIn)) ∧
    (∀ lam ∈ Ico 0 eps, ckNorm 3 rIn (phiLam φ₀ vStar lam) ≤
      ckNorm 3 rIn φ₀ + eps * ckNorm 3 rIn (Chi.profile 5 (vStar / 2))) ∧
    (∀ lam ∈ Ico 0 eps, ∀ lam₀ ∈ Ico 0 eps,
      ckNorm 2 rIn (fun x => phiLam φ₀ vStar lam x - phiLam φ₀ vStar lam₀ x) ≤
        |lam - lam₀| * ckNorm 3 rIn (Chi.profile 5 (vStar / 2))) := by
  have hc : ContDiffOn ℝ 3 (Chi.profile 5 (vStar / 2)) (Icc 0 rIn) :=
    (Chi.profile_contDiffOn_p (by linarith : 0 < vStar / 2)
      (by linarith : vStar / 2 < rIn)).of_le (by norm_num)
  refine ⟨fun lam _ => bpReg_members_of_inputs hv hvr B0_DATA lam, ?_, ?_⟩
  · intro lam hlam
    apply ckNorm_le (add_nonneg ckNorm_nonneg (mul_nonneg heps.le ckNorm_nonneg))
    intro j hj x hx
    rw [bpReg_derivatives hv hvr B0_DATA hj lam hx]
    calc
      |_ + _| ≤ |iteratedDerivWithin j φ₀ (Icc 0 rIn) x| +
          |lam * iteratedDerivWithin j (Chi.profile 5 (vStar / 2)) (Icc 0 rIn) x| := abs_add_le _ _
      _ ≤ ckNorm 3 rIn φ₀ + eps * ckNorm 3 rIn (Chi.profile 5 (vStar / 2)) := by
        rw [abs_mul, abs_of_nonneg hlam.1]
        exact add_le_add (abs_le_ckNorm B0_DATA hj hx)
          (mul_le_mul hlam.2.le (abs_le_ckNorm hc hj hx) (abs_nonneg _) heps.le)
  · intro lam _ lam₀ _
    have heq : (fun x => phiLam φ₀ vStar lam x - phiLam φ₀ vStar lam₀ x) =
        (fun x => (lam - lam₀) * Chi.profile 5 (vStar / 2) x) := by
      funext x; simp only [phiLam]; ring
    rw [heq]
    apply ckNorm_le (mul_nonneg (abs_nonneg _) ckNorm_nonneg)
    intro j hj x hx
    rw [iteratedDerivWithin_const_mul_field, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_ckNorm hc (by omega) hx) (abs_nonneg _)

/-- Graph node BP-REG, continuity consequence of C3: uniform convergence of the within derivatives of order at most two,
including right-continuity at zero. -/
theorem bpReg_continuity_of_inputs {rIn vStar eps : ℝ} (hv : 0 < vStar)
    (hvr : vStar < 2 * rIn) {φ₀ : ℝ → ℝ}
    (B0_DATA : ContDiffOn ℝ 3 φ₀ (Icc 0 rIn)) {j : ℕ} (hj : j ≤ 2)
    (lam₀ : ℝ) :
    TendstoUniformlyOn (fun lam => iteratedDerivWithin j (phiLam φ₀ vStar lam) (Icc 0 rIn))
      (iteratedDerivWithin j (phiLam φ₀ vStar lam₀) (Icc 0 rIn))
      (𝓝[Ico 0 eps] lam₀) (Icc 0 rIn) := by
  have hc : ContDiffOn ℝ 3 (Chi.profile 5 (vStar / 2)) (Icc 0 rIn) :=
    (Chi.profile_contDiffOn_p (by linarith : 0 < vStar / 2)
      (by linarith : vStar / 2 < rIn)).of_le (by norm_num)
  let M := ckNorm 3 rIn (Chi.profile 5 (vStar / 2))
  have hM : 0 ≤ M := ckNorm_nonneg
  have hlim : Tendsto (fun lam : ℝ => |lam - lam₀| * (M + 1))
      (𝓝[Ico 0 eps] lam₀) (𝓝 0) := by
    have hh : ContinuousAt (fun lam : ℝ => |lam - lam₀| * (M + 1)) lam₀ := by fun_prop
    simpa using hh.tendsto.mono_left nhdsWithin_le_nhds
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  filter_upwards [hlim.eventually (Iio_mem_nhds hδ)] with lam hlam x hx
  rw [Real.dist_eq, bpReg_derivatives hv hvr B0_DATA (by omega) lam₀ hx,
    bpReg_derivatives hv hvr B0_DATA (by omega) lam hx]
  have heq :
      iteratedDerivWithin j φ₀ (Icc 0 rIn) x + lam₀ *
          iteratedDerivWithin j (Chi.profile 5 (vStar / 2)) (Icc 0 rIn) x -
        (iteratedDerivWithin j φ₀ (Icc 0 rIn) x + lam *
          iteratedDerivWithin j (Chi.profile 5 (vStar / 2)) (Icc 0 rIn) x) =
      (lam₀ - lam) * iteratedDerivWithin j (Chi.profile 5 (vStar / 2)) (Icc 0 rIn) x := by ring
  rw [heq, abs_mul, abs_sub_comm lam₀ lam]
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left ((abs_le_ckNorm (k := 3) hc (by omega) hx).trans
      (show M ≤ M + 1 by linarith)) (abs_nonneg _)) hlam

end CriticalCollapse.Bpx292
