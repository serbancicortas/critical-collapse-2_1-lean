module

public import CriticalCollapse.Proofs.RiBoot.Saturation

@[expose] public section

namespace CriticalCollapse.RiBoot

open GarfExact

/-- Graph node R1F-GAR4: the source coordinate
y=sqrt(v/u) is the ratio of the two landed square-root coordinates. -/
theorem r1fGar4_ratio {p : ℝ × ℝ} (hp : p ∈ D0) :
    b p/a p = Real.sqrt (p.2/p.1) := by
  dsimp [a,b]
  rw [← Real.sqrt_div (neg_nonneg.2 hp.2.le)]
  congr 1
  ring

/-- Graph node R1F-GAR4: the normalized
profile is exactly the printed closed form, including its fractional power. -/
theorem r1fGar4_sourceProfile (c : ℝ) {y : ℝ} (hy : 0 ≤ y) (hy1 : y < 1) :
    yProfile c y =
      -3*Real.sqrt 2*c*(5*y^6-11*y^5-11*y^4+13*y^3+13*y^2-5*y-5)/
        (16*Real.sqrt (1-y)*(1-y)^2*(1+y)^((7:ℝ)/2)) := by
  have hA : 0 < Real.sqrt (1-y) := Real.sqrt_pos.2 (by linarith)
  have hB : 0 < Real.sqrt (1+y) := Real.sqrt_pos.2 (by linarith)
  have hC : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hA2 := Real.sq_sqrt (show 0 ≤ 1-y by linarith)
  have hB2 := Real.sq_sqrt (show 0 ≤ 1+y by linarith)
  have hC2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hR : profileRadius y = Real.sqrt (1-y)*Real.sqrt (1+y)/Real.sqrt 2 := by
    unfold profileRadius
    rw [show 1-y^2 = (1-y)*(1+y) by ring,
      Real.sqrt_div (by positivity),Real.sqrt_mul (by linarith : 0 ≤ 1-y)]
  have hw : (1+y)^((7:ℝ)/2) = (Real.sqrt (1+y))^7 := by
    rw [Real.rpow_div_two_eq_sqrt _ (by linarith : 0 ≤ 1+y)]
    exact Real.rpow_natCast _ 7
  unfold yProfile
  rw [hR,hw,← hA2,← hB2]
  field_simp [hA.ne',hB.ne',hC.ne']
  ring_nf
  simp only [Real.sqrt_sq (Real.sqrt_nonneg _),
    show (Real.sqrt 2)^4 = ((Real.sqrt 2)^2)^2 by ring,hC2]
  ring

/-- Graph node R1F-GAR4: the source's exact
printed closed formula for the actual normalized third outgoing derivative. -/
theorem r1fGar4_ySourceClosed (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) (ht : p.1 < p.2) :
    let y := Real.sqrt (p.2/p.1)
    garfY c p*|p.2|^((7:ℝ)/2) =
      -3*Real.sqrt 2*c*(5*y^6-11*y^5-11*y^4+13*y^3+13*y^2-5*y-5)/
        (16*Real.sqrt (1-y)*(1-y)^2*(1+y)^((7:ℝ)/2)) := by
  dsimp only
  rw [r1fGar4_yClosed c hp ht,← r1fGar4_ratio hp]
  have hr := garfExact_roots hp
  apply r1fGar4_sourceProfile c (div_nonneg hr.2.1.le hr.1.le)
  apply (div_lt_one hr.1).2
  nlinarith [hr.2.2.1,hr.2.2.2]

end CriticalCollapse.RiBoot
