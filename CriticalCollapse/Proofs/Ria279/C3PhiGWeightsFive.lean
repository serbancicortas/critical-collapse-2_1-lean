module

public import CriticalCollapse.Proofs.Ria279.E6Algebra

@[expose] public section
namespace CriticalCollapse.Ria279

/-- Graph node RIB-C3PHI, P-G2 weight comparisons (RI-GAPS-B
L278–303): the two scalar minima and the two small geometric weights
control the singular product factors in the second weighted wave source.
Here S=sqrt(r), X=(U/V)^(c²), Z=X/sqrt(U V). -/
theorem ribC3phi_PG2weights5 {S U V X Z : ℝ}
    (hS : 0 < S) (hU : 0 < U) (hV : 0 < V) (hVU : V ≤ U)
    (hSU : S^2 ≤ U) (hX : 0 ≤ X) (hZ : 0 ≤ Z)
    (hZT : Z ≤ X/V) (hsmall1 : S^4*X ≤ 1) (hsmall2 : S^2*U*Z*V ≤ 1) :
    X/V ≤ X*U/V^2 ∧ Z ≤ X*U/V^2 ∧ S^4*Z*V ≤ 1 ∧
      S^6*Z*V/U ≤ 1 ∧ S^4*X*V/U ≤ 1 ∧
      S^4*Z*V^2/U ≤ 1 ∧ S^6*Z*X*V^2 ≤ 1 := by
  have hscale : 1 ≤ U/V := (one_le_div hV).2 hVU
  have hsmall3 : S^4*Z*V ≤ 1 := by
    calc
      _ ≤ S^4*(X/V)*V := by gcongr
      _ = S^4*X := by field_simp
      _ ≤ 1 := hsmall1
  have hsmall4 : S^6*Z*V/U ≤ 1 := by
    calc
      _ = (S^2/U)*(S^4*Z*V) := by ring
      _ ≤ 1*1 := mul_le_mul ((div_le_one hU).2 hSU) hsmall3 (by positivity) (by norm_num)
      _ = 1 := one_mul _
  have hsmall5 : S^4*X*V/U ≤ 1 := by
    calc
      _ = (S^4*X)*(V/U) := by ring
      _ ≤ 1*1 := mul_le_mul hsmall1 ((div_le_one hU).2 hVU) (by positivity) (by norm_num)
      _ = 1 := one_mul _
  have hsmall6 : S^4*Z*V^2/U ≤ 1 := by
    calc
      _ = (S^4*Z*V)*(V/U) := by ring
      _ ≤ 1*1 := mul_le_mul hsmall3 ((div_le_one hU).2 hVU) (by positivity) (by norm_num)
      _ = 1 := one_mul _
  have hsmall7 : S^6*Z*X*V^2 ≤ 1 := by
    calc
      _ = (S^2*U*Z*V)*(S^4*X*V/U) := by field_simp
      _ ≤ 1*1 := mul_le_mul hsmall2 hsmall5 (by positivity) (by norm_num)
      _ = 1 := one_mul _
  have hT : X/V ≤ X*U/V^2 := by
    calc
      _ ≤ (X/V)*(U/V) := le_mul_of_one_le_right (by positivity) hscale
      _ = _ := by ring
  exact ⟨hT,hZT.trans hT,hsmall3,hsmall4,hsmall5,hsmall6,hsmall7⟩

end CriticalCollapse.Ria279
