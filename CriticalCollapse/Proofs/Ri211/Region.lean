module

public import CriticalCollapse.Proofs.LocRi191.RegionGeometry
public import CriticalCollapse.Proofs.CentreExt.RhoTCoordinates

@[expose] public section
namespace CriticalCollapse.Ri211
open Set CentreExt

/--: the general-K Region I carrier, with d=c^2 and
upper boundary v_K(u)=-K*|u|^(d+2). The paper's exponent 1+alpha/c^2 equals d+2. -/
noncomputable def regionK (d K uIn : ℝ) : Set (ℝ × ℝ) :=
  {p | uIn ≤ p.1 ∧ p.1 < 0 ∧ p.1 ≤ p.2 ∧ p.2 ≤ -(K*|p.1|^(d+2))}

/--: epsilon_K(s)=K^(-c^2)*|s|^(2-alpha), with d=c^2
and alpha=d*(d+1). This is the source smallness weight, not a result predicate. -/
noncomputable def epsilonK (d K s : ℝ) : ℝ := K^(-d)*|s|^(2-d*(d+1))

/-- Graph node RIA-ES: the exact Region I power
weight, with coefficient one, before imposing any solution estimate. -/
theorem riaEs_region_weight {d K uIn : ℝ} (hd : 0 ≤ d) (hK : 0 < K)
    {p : ℝ × ℝ} (hp : p ∈ regionK d K uIn) :
    |p.1|^2*(|p.1|/|p.2|)^d ≤ epsilonK d K p.1 := by
  let α := d*(d+1)
  have hU : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  have hv : p.2 < 0 := hp.2.2.2.trans_lt (neg_neg_of_pos
    (mul_pos hK (Real.rpow_pos_of_pos hU _)))
  have hV : 0 < |p.2| := abs_pos.mpr hv.ne
  have hbase : K*|p.1|^(d+2) ≤ |p.2| := by rw [abs_of_neg hv]; linarith only [hp.2.2.2]
  have hpow := Real.rpow_le_rpow (mul_nonneg hK.le (Real.rpow_nonneg hU.le _)) hbase hd
  have hex : (d+2)*d = d+α := by dsimp [α]; ring
  have hpow' : K^d*|p.1|^(d+α) ≤ |p.2|^d := by
    simpa only [Real.mul_rpow hK.le (Real.rpow_nonneg hU.le _),← Real.rpow_mul hU.le,hex] using hpow
  have hratio : (|p.1|/|p.2|)^d ≤ K^(-d)*|p.1|^(-α) := by
    rw [Real.div_rpow hU.le hV.le]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hV d)).2
    have hh := mul_le_mul_of_nonneg_left hpow'
      (show 0 ≤ K^(-d)*|p.1|^(-α) by positivity)
    have he : (K^(-d)*|p.1|^(-α))*(K^d*|p.1|^(d+α)) = |p.1|^d := by
      calc
        _ = (K^(-d)*K^d)*(|p.1|^(-α)*|p.1|^(d+α)) := by ring
        _ = _ := by rw [← Real.rpow_add hK,← Real.rpow_add hU]; ring_nf; simp
    rw [he] at hh
    exact hh
  have hh := mul_le_mul_of_nonneg_left hratio (sq_nonneg |p.1|)
  have he : |p.1|^2*(K^(-d)*|p.1|^(-α)) = epsilonK d K p.1 := by
    dsimp [epsilonK]
    rw [← Real.rpow_two]
    have hx := Real.rpow_add hU (2:ℝ) (-α)
    rw [show 2 + -α = 2-α by ring] at hx
    rw [hx]
    ring
  exact hh.trans_eq he

/-- Graph node RIA-ES: the source smallness at u_in
controls the geometric weight on every centre triangle in the general region. -/
theorem riaEs_region_small {d K uIn C : ℝ} (hd : 0 ≤ d) (hd1 : d < 1)
    (hK : 0 < K) (hC : 0 ≤ C) (huIn : uIn < 0)
    (hsmall : C*epsilonK d K uIn ≤ 1/64)
    {p : ℝ × ℝ} (hp : p ∈ regionK d K uIn) :
    C*|p.1|^2*(|p.1|/|p.2|)^d ≤ 1/64 := by
  have he : 0 ≤ 2-d*(d+1) := by
    have hh := mul_nonneg (show 0 ≤ 1-d by linarith) (show 0 ≤ d+2 by positivity)
    nlinarith only [hh]
  have habs : |p.1| ≤ |uIn| := by rw [abs_of_neg hp.2.1,abs_of_neg huIn]; linarith only [hp.1]
  have hm := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg p.1) habs he)
    (Real.rpow_nonneg hK.le (-d))
  have hw := riaEs_region_weight hd hK hp
  have h1 := mul_le_mul_of_nonneg_left hw hC
  have h2 := mul_le_mul_of_nonneg_left hm hC
  change C*(K^(-d)*|p.1|^(2-d*(d+1))) ≤ C*(K^(-d)*|uIn|^(2-d*(d+1))) at h2
  dsimp only [epsilonK] at h1 hsmall
  nlinarith only [h1,h2,hsmall]

/-- Graph node RIA-ES (Fact B): the general-K region
contains the whole centre triangle below each of its points. -/
theorem riaEs_region_triangle {d K uIn : ℝ} (hd : 0 ≤ d) (hK : 0 < K)
    {p : ℝ × ℝ} (hp : p ∈ regionK d K uIn) : centreTriangle p.1 p.2 ⊆ regionK d K uIn := by
  have hv : p.2 < 0 := hp.2.2.2.trans_lt (neg_neg_of_pos
    (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)))
  intro q hq
  have hq0 : q.1 < 0 := hq.2.1.trans_lt (hq.2.2.trans_lt hv)
  have habs : |q.1| ≤ |p.1| := by rw [abs_of_neg hq0,abs_of_neg hp.2.1]; linarith only [hq.1]
  have hm := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg q.1) habs (by positivity : 0 ≤ d+2)) hK.le
  exact ⟨hp.1.trans hq.1,hq0,hq.2.1,by linarith only [hm,hp.2.2.2,hq.2.2]⟩

end CriticalCollapse.Ri211
