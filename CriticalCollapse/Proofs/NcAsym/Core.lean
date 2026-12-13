module

public import CriticalCollapse.Proofs.Elem.BN01
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Non-collapsing asymptotic carriers

The lapse scaling is the integrated form of the source's equation (dv log gamma),
normalized by gamma_epsilon(u_epsilon,u_epsilon)=2; see
`source/amendments/main-2026-12-04.tex` L.2342-L.2345.  The cutoff powers are
from L.2360 and Definition 6.1.
-/

namespace CriticalCollapse
namespace NCAsym

open Filter Topology Asymptotics

/-- Source L.2342-L.2345: the lapse obtained by integrating the scaled logarithmic
derivative from the normalized vertex value 2. -/
noncomputable def gammaEpsilon (gamma eps : ℝ) : ℝ :=
  2 * Real.exp ((1 - eps) ^ 2 * (Real.log gamma - Real.log 2))

/-- Graph node P:future-non-collapsing-proposition#gamma-formula-on-c-eps
(`main-2026-12-04.tex` L.2342-L.2345): normalized lapse scaling gives the stated
logarithmic identity. -/
theorem gammaFormulaOnCEps (gamma eps : ℝ) (_hgamma : 0 < gamma) :
    Real.log (gammaEpsilon gamma eps) =
      (1 - eps) ^ 2 * Real.log gamma + eps * (2 - eps) * Real.log 2 := by
  unfold gammaEpsilon
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_ne_zero _),
    Real.log_exp]
  have hlog2 : Real.log (2 : ℝ) = Real.log 2 := rfl
  rw [hlog2]
  have hcoef : 1 + (1 - eps) ^ 2 * (-1) = eps * (2 - eps) := by ring
  calc
    Real.log 2 + (1 - eps) ^ 2 * (Real.log gamma - Real.log 2) =
        (1 - eps) ^ 2 * Real.log gamma +
          (1 + (1 - eps) ^ 2 * (-1)) * Real.log 2 := by ring
    _ = (1 - eps) ^ 2 * Real.log gamma + eps * (2 - eps) * Real.log 2 := by rw [hcoef]

/-- The epsilon cutoff `u_eps=-2^(-1/eps)` and its choice identity;
source L.2360 and Definition 6.1. -/
theorem uEpsChoice (eps : ℝ) (heps : 0 < eps) :
    Elem.uEps eps < 0 ∧ |Elem.uEps eps| ^ (-2 * eps) = 4 := by
  exact ⟨Elem.uEps_neg heps, Elem.bn01_abs_rpow_neg_two_eps heps⟩

/-- The negative cutoff is uniquely fixed by its choice equation;
source Definition 6.1 and L.2360. -/
theorem uEps_eq_of_choice {eps u : ℝ} (heps : 0 < eps) (hu : u < 0)
    (hchoice : |u| ^ (-2 * eps) = 4) : u = Elem.uEps eps := by
  have huPos : 0 < |u| := abs_pos.mpr (ne_of_lt hu)
  have hbase := Elem.bn01_abs_rpow_neg_two_eps heps
  have hbasePos : 0 < |Elem.uEps eps| :=
    abs_pos.mpr (ne_of_lt (Elem.uEps_neg heps))
  have hlog1 := congrArg Real.log hchoice
  rw [Real.log_rpow huPos] at hlog1
  have hlog2 := congrArg Real.log hbase
  rw [Real.log_rpow hbasePos] at hlog2
  have hcoef : -2 * eps ≠ 0 := ne_of_lt (by nlinarith)
  have hlogEq : Real.log |u| = Real.log |Elem.uEps eps| :=
    mul_left_cancel₀ hcoef (hlog1.trans hlog2.symm)
  have habs : |u| = |Elem.uEps eps| := by
    have hexp := congrArg Real.exp hlogEq
    rw [Real.exp_log huPos, Real.exp_log hbasePos] at hexp
    exact hexp
  rw [abs_of_neg hu, abs_of_neg (Elem.uEps_neg heps)] at habs
  linarith

/-- Graph node P:future-non-collapsing-proposition#u-eps-choice-asymptotics
(`main-2026-12-04.tex` L.2360): for `alpha<2`, the first cutoff power is little-o
of epsilon, and hence is O(epsilon), while the other two asserted relations hold. -/
theorem uEpsChoiceAsymptotics_explicit {alpha : ℝ} (halpha : alpha < 2) :
    (fun eps : ℝ => |Elem.uEps eps| ^ (2 - alpha)) =o[𝓝[>] 0]
      (fun eps : ℝ => eps) ∧
    (fun eps : ℝ => |Elem.uEps eps| ^ (eps ^ 2) - 1) =O[𝓝[>] 0]
      (fun eps : ℝ => eps) ∧
    (∀ eps : ℝ, 0 < eps → |Elem.uEps eps| ^ (-4 * eps) = 16) := by
  refine ⟨Elem.bn01_rpow_isLittleO (by linarith), Elem.bn01_rpow_sq_isBigO, ?_⟩
  intro eps heps
  have hpow : (-4 * eps) = 2 * (-2 * eps) := by ring
  have hpos : 0 < |Elem.uEps eps| := abs_pos.mpr (ne_of_lt (Elem.uEps_neg heps))
  rw [hpow]
  calc
    |Elem.uEps eps| ^ (2 * (-2 * eps)) =
        |Elem.uEps eps| ^ ((-2 * eps) * 2) := by congr 1; ring
    _ = |Elem.uEps eps| ^ (-2 * eps) * |Elem.uEps eps| ^ (-2 * eps) := by
      rw [show (-2 * eps) * 2 = (-2 * eps) + (-2 * eps) by ring,
        Real.rpow_add hpos]
    _ = 16 := by rw [Elem.bn01_abs_rpow_neg_two_eps heps]; norm_num

/-- Graph node P:future-non-collapsing-proposition#u-eps-choice-asymptotics
(`main-2026-12-04.tex` L.2360): the three asymptotic relations hold for every
negative choice function satisfying `|u_eps|^(-2 eps)=4`. The constants furnished
by the little-o/big-O statements depend on `alpha` alone, hence only on the source
parameters `n, |Lambda|` through `alpha`. -/
theorem uEpsChoiceAsymptotics {alpha : ℝ} (halpha : alpha < 2)
    {uChoice : ℝ → ℝ} (hneg : ∀ eps, 0 < eps → uChoice eps < 0)
    (hchoice : ∀ eps, 0 < eps → |uChoice eps| ^ (-2 * eps) = 4) :
    (fun eps : ℝ => |uChoice eps| ^ (2 - alpha)) =o[𝓝[>] 0]
      (fun eps : ℝ => eps) ∧
    (fun eps : ℝ => |uChoice eps| ^ (eps ^ 2) - 1) =O[𝓝[>] 0]
      (fun eps : ℝ => eps) ∧
    (∀ eps : ℝ, 0 < eps → |uChoice eps| ^ (-4 * eps) = 16) := by
  have heq1 : (fun eps : ℝ => |uChoice eps| ^ (2 - alpha)) =ᶠ[𝓝[>] 0]
      (fun eps : ℝ => |Elem.uEps eps| ^ (2 - alpha)) := by
    filter_upwards [self_mem_nhdsWithin] with eps heps
    rw [uEps_eq_of_choice heps (hneg eps heps) (hchoice eps heps)]
  have heq2 : (fun eps : ℝ => |uChoice eps| ^ (eps ^ 2) - 1) =ᶠ[𝓝[>] 0]
      (fun eps : ℝ => |Elem.uEps eps| ^ (eps ^ 2) - 1) := by
    filter_upwards [self_mem_nhdsWithin] with eps heps
    rw [uEps_eq_of_choice heps (hneg eps heps) (hchoice eps heps)]
  refine ⟨(uEpsChoiceAsymptotics_explicit halpha).1.congr' heq1.symm EventuallyEq.rfl,
    (uEpsChoiceAsymptotics_explicit halpha).2.1.congr' heq2.symm EventuallyEq.rfl, ?_⟩
  intro eps heps
  rw [uEps_eq_of_choice heps (hneg eps heps) (hchoice eps heps)]
  exact (uEpsChoiceAsymptotics_explicit halpha).2.2 eps heps

end NCAsym
end CriticalCollapse
