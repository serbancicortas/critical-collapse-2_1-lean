module

public import CriticalCollapse.Proofs.Ri211.Region
public import CriticalCollapse.Proofs.LocRi191.Triangle

@[expose] public section
namespace CriticalCollapse.Ria279
open Set CentreExt

/-- Graph node C2PHI-E, L0/E1 (C2PHI-I L111–127,L200–213): both
source kernels X^d and Z are monotone on a contained centre triangle. -/
theorem c2phiE_kernel_mono {u v d : ℝ} (hv : v < 0) (hd : 1/2 ≤ d)
    {q : ℝ × ℝ} (hq : q ∈ centreTriangle u v) :
    (|q.1|/|q.2|)^d ≤ (|u|/|v|)^d ∧
      |q.1|^(d-1/2)*|q.2|^(-d-1/2) ≤ |u|^(d-1/2)*|v|^(-d-1/2) := by
  have hqv : q.2 < 0 := hq.2.2.trans_lt hv
  have hqu : q.1 < 0 := hq.2.1.trans_lt hqv
  have hu : u < 0 := hq.1.trans_lt hqu
  have hU : |q.1| ≤ |u| := by rw [abs_of_neg hqu,abs_of_neg hu]; linarith only [hq.1]
  have hV : |v| ≤ |q.2| := by rw [abs_of_neg hqv,abs_of_neg hv]; linarith only [hq.2.2]
  have hratio : |q.1|/|q.2| ≤ |u|/|v| :=
    (div_le_div_of_nonneg_right hU (abs_nonneg _)).trans
      (div_le_div_of_nonneg_left (abs_nonneg u) (abs_pos.mpr hv.ne) hV)
  refine ⟨Real.rpow_le_rpow (by positivity) hratio (by linarith only [hd]),?_⟩
  exact mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) hU (by linarith only [hd]))
    (Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hv.ne) hV (by linarith only [hd]))
    (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)

/-- Graph node C2PHI-E, E1 (C2PHI-I L201–213): the actual area and
quadratic-density estimates, with the source 1/64 smallness, give the
linear supremum contraction 128*C0^2+M/2. -/
theorem c2phiE_step_numeric {C R X Z M gap : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hX : 0 ≤ X) (_hZ : 0 ≤ Z) (hM : 0 ≤ M)
    (hgap : 0 ≤ gap) (hgapR : gap ≤ 4*R) (hsmall : C*R^2*X ≤ 1/64) :
    2*(2*C*R*X)*gap*(M*(R^5*Z^2))+(16*C^2*R^3*Z^2)*gap^2/2 ≤
      (128*C^2+M/2)*(R^5*Z^2) := by
  have hlen := mul_le_mul_of_nonneg_right hgapR (show 0 ≤ 4*C*R*X by positivity)
  have hsm := mul_le_mul_of_nonneg_right hsmall (by norm_num : (0:ℝ) ≤ 16)
  have hcub : 2*(2*C*R*X)*gap ≤ 1/4 := by nlinarith only [hlen,hsm]
  have hcub' := mul_le_mul_of_nonneg_right hcub (show 0 ≤ M*(R^5*Z^2) by positivity)
  have hsq := pow_le_pow_left₀ hgap hgapR 2
  have hforcing := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 16*C^2*R^3*Z^2 by positivity)
  have hMW : 0 ≤ M*(R^5*Z^2) := by positivity
  nlinarith only [hcub',hforcing,hMW]

end CriticalCollapse.Ria279
