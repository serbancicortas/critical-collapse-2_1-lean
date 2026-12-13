module

public import CriticalCollapse.Proofs.Phia285.R1F
public import CriticalCollapse.Proofs.Ria279.C3PhiCommuteFive

@[expose] public section
namespace CriticalCollapse.Remainder
open Set DoubleNull Phia285

/-- Graph node R1F-MIX3 (REGION-I-FOURTH L265–276), numerical
six-term estimate followed by division by the off-centre radius. -/
theorem mixedScale (A B δ : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ C > 0, ∀ U V : ℝ, 0 < U → 0 < V → V ≤ U →
    ∀ r ru rv rvv rvvv ruv ruvv fu fv fvv fvvv fuv fuvv fuvvv : ℝ,
      δ*U/4 ≤ r →
      |ru| ≤ A → |rv| ≤ A → |rvv| ≤ A*V^(-1:ℝ) →
      |rvvv| ≤ A*V^(-2:ℝ) → |ruv| ≤ A*V^(-1:ℝ) → |ruvv| ≤ A*V^(-2:ℝ) →
      |fu| ≤ B*U^(-1:ℝ) →
      |fv| ≤ B*(U^(-(1/2:ℝ))*V^(-(1/2:ℝ))) →
      |fvv| ≤ B*(U^(-(1/2:ℝ))*V^(-(3/2:ℝ))) →
      |fvvv| ≤ B*(U^(-(1/2:ℝ))*V^(-(5/2:ℝ))) →
      |fuv| ≤ B*(U^(-1:ℝ)*V^(-1:ℝ)) →
      |fuvv| ≤ B*(U^(-1:ℝ)*V^(-2:ℝ)) →
      2*r*fuvvv = -(5*rv*fuvv+4*rvv*fuv+ru*fvvv+
        2*ruv*fvv+ruvv*fv+rvvv*fu) →
      |fuvvv| ≤ C*(U^(-1:ℝ)*V^(-3:ℝ)) := by
  let K := 14*A*B
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨1+2*K/δ, by positivity, ?_⟩
  intro U V hU hV hVU r ru rv rvv rvvv ruv ruvv fu fv fvv fvvv fuv fuvv fuvvv
    hr hru hrv hrvv hrvvv hruv hruvv hfu hfv hfvv hfvvv hfuv hfuvv he
  have hfu' : |fu| ≤ B*(U^(-1:ℝ)*V^(0:ℝ)) := by simpa using hfu
  have hru' : |ru| ≤ A*(U^(0:ℝ)*V^(0:ℝ)) := by simpa using hru
  have hrv' : |rv| ≤ A*(U^(0:ℝ)*V^(0:ℝ)) := by simpa using hrv
  have hrvv' : |rvv| ≤ A*(U^(0:ℝ)*V^(-1:ℝ)) := by simpa using hrvv
  have hrvvv' : |rvvv| ≤ A*(U^(0:ℝ)*V^(-2:ℝ)) := by simpa using hrvvv
  have hruv' : |ruv| ≤ A*(U^(0:ℝ)*V^(-1:ℝ)) := by simpa using hruv
  have hruvv' : |ruvv| ≤ A*(U^(0:ℝ)*V^(-2:ℝ)) := by simpa using hruvv
  have t1 := scale_product hU hV hVU hA hB hrv' hfuvv
    (A := 0) (B := -3) (by norm_num) (by norm_num)
  have t2 := scale_product hU hV hVU hA hB hrvv' hfuv
    (A := 0) (B := -3) (by norm_num) (by norm_num)
  have t3 := scale_product hU hV hVU hA hB hru' hfvvv
    (A := 0) (B := -3) (by norm_num) (by norm_num)
  have t4 := scale_product hU hV hVU hA hB hruv' hfvv
    (A := 0) (B := -3) (by norm_num) (by norm_num)
  have t5 := scale_product hU hV hVU hA hB hruvv' hfv
    (A := 0) (B := -3) (by norm_num) (by norm_num)
  have t6 := scale_product hU hV hVU hA hB hrvvv' hfu'
    (A := 0) (B := -3) (by norm_num) (by norm_num)
  simp only [Real.rpow_zero, one_mul] at t1 t2 t3 t4 t5 t6
  have hn : |2*r*fuvvv| ≤ K*V^(-3:ℝ) := by
    rw [he, abs_neg]
    have hab : |5*rv*fuvv+4*rvv*fuv+ru*fvvv+2*ruv*fvv+ruvv*fv+rvvv*fu| ≤
        5*|rv*fuvv|+4*|rvv*fuv|+|ru*fvvv|+2*|ruv*fvv|+|ruvv*fv|+|rvvv*fu| := by
      calc
        _ ≤ |5*rv*fuvv+4*rvv*fuv+ru*fvvv+2*ruv*fvv+ruvv*fv|+|rvvv*fu| := abs_add_le _ _
        _ ≤ (|5*rv*fuvv+4*rvv*fuv+ru*fvvv+2*ruv*fvv|+|ruvv*fv|)+|rvvv*fu| := by gcongr; exact abs_add_le _ _
        _ ≤ ((|5*rv*fuvv+4*rvv*fuv+ru*fvvv|+|2*ruv*fvv|)+|ruvv*fv|)+|rvvv*fu| := by gcongr; exact abs_add_le _ _
        _ ≤ (((|5*rv*fuvv+4*rvv*fuv|+|ru*fvvv|)+|2*ruv*fvv|)+|ruvv*fv|)+|rvvv*fu| := by gcongr; exact abs_add_le _ _
        _ ≤ ((((|5*rv*fuvv|+|4*rvv*fuv|)+|ru*fvvv|)+|2*ruv*fvv|)+|ruvv*fv|)+|rvvv*fu| := by gcongr; exact abs_add_le _ _
        _ = _ := by simp only [abs_mul]; norm_num; ring
    dsimp only [K]
    linarith
  have hh := r1fT_divideRadius hU hV hδ hK hr hn
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end CriticalCollapse.Remainder
