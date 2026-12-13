module

public import CriticalCollapse.Proofs.NCData.Regions
public import CriticalCollapse.Proofs.RiiEps.RealBulk

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set NCData

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR64B-CLOSE §3.1: a single epsilon cutoff puts the actual perturbed
real index in the interval used by every bulk estimate. Both signs of c
are included, and no integrality of the perturbed index is assumed. -/
theorem firstStrip_perturbedIndexWindow (n : ℝ) (hn : 4 ≤ n) :
    ∃ E > 0, E ≤ 1 ∧ ∀ c : ℝ, c^2 = 1-1/(2*n) →
      ∀ eps ∈ Icc (0:ℝ) E,
      let a := (cEps c eps)^2
      let m := 1/(2*(1-a))
      3/4 ≤ a ∧ a < 1 ∧ n-0.02 ≤ m ∧ m ≤ n ∧
        RiiEps.squareParameter m = a := by
  let E := min 1 (1/(200*n^2))
  have hn0 : 0 < n := by linarith
  have hE : 0 < E := lt_min one_pos (by positivity)
  refine ⟨E,hE,min_le_left _ _,?_⟩
  intro c hc eps heps a m
  have he0 : 0 ≤ eps := heps.1
  have he1 : eps ≤ 1 := heps.2.trans (min_le_left _ _)
  have heN : eps ≤ 1/(200*n^2) := heps.2.trans (min_le_right _ _)
  have hc0 : 0 ≤ c^2 := sq_nonneg c
  have hc1 : c^2 < 1 := by rw [hc]; linarith only [one_div_pos.mpr (by positivity : 0 < 2*n)]
  have hcl : 7/8 ≤ c^2 := by
    rw [hc]
    have hh : 1/(2*n) ≤ 1/8 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have haeq : a = (1-eps)^2*c^2 := by dsimp [a,cEps]; ring
  have hdiff : c^2-a = eps*(2-eps)*c^2 := by rw [haeq]; ring
  have hadiff : c^2-a ≤ 2*eps := by
    rw [hdiff]
    calc
      _ ≤ eps*2*c^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith : 2-eps ≤ 2) he0) hc0
      _ ≤ _ := by nlinarith only [mul_nonneg he0 (sub_nonneg.mpr hc1.le)]
  have hac : a ≤ c^2 := by
    rw [haeq]
    exact mul_le_of_le_one_left hc0 (by nlinarith [mul_nonneg he0 (show 0 ≤ 2-eps by linarith)])
  have ha1 : a < 1 := hac.trans_lt hc1
  have hm0 : 0 < m := by dsimp [m]; positivity
  have hnparam : 1/(2*(1-c^2)) = n := by
    rw [hc]
    field_simp
    ring
  have hmn : m ≤ n := by
    rw [← hnparam]
    dsimp [m]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hid : n-m = 2*n*m*(c^2-a) := by
    rw [← hnparam]
    dsimp [m]
    field_simp [show 1-c^2 ≠ 0 by linarith,show 1-a ≠ 0 by linarith]
    ring
  have hgap : n-m ≤ 4*n^2*eps := by
    rw [hid]
    calc
      _ ≤ 2*n*m*(2*eps) := mul_le_mul_of_nonneg_left hadiff (by positivity)
      _ ≤ 4*n^2*eps := by
        nlinarith only [mul_le_mul_of_nonneg_right hmn (show 0 ≤ 4*n*eps by positivity)]
  have hsmall : 4*n^2*eps ≤ 0.02 := by
    have hh := (le_div_iff₀ (show 0 < 200*n^2 by positivity)).mp heN
    nlinarith only [hh]
  have heabs : eps ≤ 1/16 := by
    have hh : 1/(200*n^2) ≤ 1/16 :=
      (div_le_iff₀ (show 0 < 200*n^2 by positivity)).mpr (by nlinarith)
    exact heN.trans hh
  have ha : 3/4 ≤ a := by linarith only [hadiff,hcl,heabs]
  refine ⟨ha,ha1,by linarith only [hgap,hsmall],hmn,?_⟩
  dsimp [RiiEps.squareParameter,m]
  field_simp [show 1-a ≠ 0 by linarith]
  ring

end CriticalCollapse.EpsChainB
