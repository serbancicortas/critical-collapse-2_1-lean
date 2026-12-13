module

public import CriticalCollapse.Proofs.Ria279.WeightedSecondFormula

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Filter Topology DoubleNull Cont180 Rij276

/-- Graph node RIB-C3PHI, P-G2 sqrt jets (RI-GAPS-B L266–270):
the actual first and second derivatives of sqrt(r) at positive radius. -/
theorem ribC3phi_sqrtJets6 {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hrp : 0 < r p) :
    let S := fun q => Real.sqrt (r q)
    partialV D S p = partialV D r p/(2*S p) ∧
    partialV D (partialV D S) p = partialV D (partialV D r) p/(2*S p)-
      (partialV D r p)^2/(4*(S p)^3) := by
  intro S
  constructor
  · exact partialV_sqrt (hD p hp) (hr.differentiableOn (by norm_num) p hp) hrp.ne'
  · have ee := sqrtProduct_secondV (f := fun _ => 1) hD hr contDiffOn_const hp hrp
    have ec (b : ℝ) : partialV D (fun _ => b) = (fun _ => 0) := by
      funext q
      simp [partialV]
    simpa only [ec,mul_zero,mul_one,one_mul,zero_add,add_zero,zero_div,pow_two] using ee

/-- Graph node RIB-C3PHI, P-G2 sqrt estimates (RI-GAPS-B L270):
the two required normalized sqrt jet bounds follow from the radius jets. -/
theorem ribC3phi_sqrtBounds6 {S U V X J rv rvv Sv Svv : ℝ}
    (hS : 0 < S) (hU : 0 < U) (hV : 0 < V) (hX : 0 ≤ X) (hJ : 0 ≤ J)
    (hrv : |rv| ≤ 1) (hrvv : |rvv| ≤ J*S^2*X*U/V)
    (e1 : Sv = rv/(2*S)) (e2 : Svv = rvv/(2*S)-rv^2/(4*S^3)) :
    |Sv| ≤ 1/S ∧ |Svv| ≤ (J+1)*(S*X*U/V+1/S^3) := by
  have b1 : |Sv| ≤ 1/(2*S) := by
    rw [e1,abs_div,abs_of_pos (by positivity : 0 < 2*S)]
    exact div_le_div_of_nonneg_right hrv (by positivity)
  have b2 : |rvv/(2*S)| ≤ J*(S*X*U/V)/2 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*S)]
    calc
      _ ≤ (J*S^2*X*U/V)/(2*S) := div_le_div_of_nonneg_right hrvv (by positivity)
      _ = _ := by field_simp
  have b3 : |rv^2/(4*S^3)| ≤ 1/(4*S^3) := by
    rw [abs_div,abs_pow,abs_of_pos (by positivity : 0 < 4*S^3)]
    calc
      _ ≤ 1^2/(4*S^3) := by gcongr
      _ = _ := by norm_num
  have b4 := (abs_sub (rvv/(2*S)) (rv^2/(4*S^3))).trans (add_le_add b2 b3)
  have hn1 : 0 ≤ S*X*U/V := by positivity
  have hn2 : 0 ≤ 1/S^3 := by positivity
  have hn3 : 0 ≤ J*(1/S^3) := mul_nonneg hJ hn2
  constructor
  · exact b1.trans (one_div_le_one_div_of_le hS (by linarith only [hS]))
  · rw [e2]
    have hn4 : 0 ≤ J*(S*X*U/V) := mul_nonneg hJ hn1
    have eb : 1/(4*S^3) = (1/S^3)/4 := by ring
    rw [eb] at b4
    nlinarith only [b4,hn1,hn2,hn3,hn4]

end CriticalCollapse.Ria279
