module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.RiiEps

/-- Graph node RIIE2-M (STRIP2-CLOSE §2.3 and L.2686–2689):
the two-sided original-chart weights imply the weights used in the
renormalized strip transport. The same fixed comparison constant
handles the Jacobian, the transverse power and the exponent shift. -/
theorem strip_comparison_weights {U a ae q V w A B J g rv : ℝ}
    (hU : 0 < U) (hq : 0 ≤ q) (hA : 1 ≤ A) (hB : 0 < B)
    (hJV : A⁻¹ ≤ J ∧ J ≤ A)
    (hw : |V| ≤ A*|w| ∧ |w| ≤ A*|V|)
    (hshift : U^a ≤ U^ae ∧ U^ae ≤ 4*U^a)
    (hg : let d := U^(a+2)+|V|^q; B⁻¹*d ≤ U^ae/g ∧ U^ae/g ≤ B*d)
    (hr : let d := U^(a+2)+|V|^q; B⁻¹*d ≤ rv ∧ rv ≤ B*d) :
    let d := U^(a+2)+|w|^q
    let C := 4*max 1 B*A*A^q
    d/C ≤ rv/J ∧ rv/J ≤ C*d ∧ U^a/(C*d) ≤ g ∧ g ≤ C*U^a/d := by
  let x := U^(a+2)+|V|^q
  let y := U^(a+2)+|w|^q
  let H := A^q
  let K := max 1 B
  let C := 4*K*A*H
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hK : 1 ≤ K := le_max_left _ _
  have hBK : B ≤ K := le_max_right _ _
  have hH : 1 ≤ H := Real.one_le_rpow hA hq
  have hC : 0 < C := by dsimp [C]; positivity
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 < y := by dsimp [y]; positivity
  have hJ : 0 < J := (inv_pos.mpr hA0).trans_le hJV.1
  have hAJ : 1 ≤ A*J := by
    have hh := mul_le_mul_of_nonneg_left hJV.1 hA0.le
    rwa [mul_inv_cancel₀ hA0.ne'] at hh
  have hyx : y ≤ H*x := by
    have hh := Real.rpow_le_rpow (abs_nonneg w) hw.2 hq
    rw [Real.mul_rpow hA0.le (abs_nonneg V)] at hh
    have hbase := mul_le_mul_of_nonneg_right hH (Real.rpow_nonneg hU.le (a+2))
    simpa only [one_mul, x, y, H, mul_add] using add_le_add hbase hh
  have hxy : x ≤ H*y := by
    have hh := Real.rpow_le_rpow (abs_nonneg V) hw.1 hq
    rw [Real.mul_rpow hA0.le (abs_nonneg w)] at hh
    have hbase := mul_le_mul_of_nonneg_right hH (Real.rpow_nonneg hU.le (a+2))
    simpa only [one_mul, x, y, H, mul_add] using add_le_add hbase hh
  have hBA : B*H*A ≤ C := by
    dsimp only [C]
    calc
      B*H*A ≤ K*H*A := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hBK (by positivity)) hA0.le
      _ ≤ 4*K*A*H := by nlinarith only [show 0 ≤ K*H*A by positivity]
  have hB4 : 4*B*H ≤ C := by
    dsimp only [C]
    calc
      4*B*H ≤ 4*K*H := by gcongr
      _ ≤ 4*K*A*H := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 4*K))
            (show 0 ≤ H from zero_le_one.trans hH)
  change B⁻¹*x ≤ U^ae/g ∧ U^ae/g ≤ B*x at hg
  change B⁻¹*x ≤ rv ∧ rv ≤ B*x at hr
  have hrv : 0 < rv := (mul_pos (inv_pos.mpr hB) hx).trans_le hr.1
  have hg0 : 0 < g := by
    have hh := (mul_pos (inv_pos.mpr hB) hx).trans_le hg.1
    rcases div_pos_iff.mp hh with hp | hn
    · exact hp.2
    · exact False.elim ((Real.rpow_nonneg hU.le ae).not_gt hn.1)
  have hradlow : x ≤ B*rv := by
    simpa only [mul_comm rv B] using (div_le_iff₀ hB).mp (show x/B ≤ rv by
      simpa only [div_eq_inv_mul] using hr.1)
  have hglow : U^ae ≤ B*x*g := (div_le_iff₀ hg0).mp hg.2
  have hghi : x*g ≤ B*U^ae := by
    have hh := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hB).mp (show x/B ≤ U^ae/g by simpa only [div_eq_inv_mul] using hg.1))
      hg0.le
    calc
      x*g ≤ U^ae/g*B*g := hh
      _ = B*U^ae := by field_simp
  change y/C ≤ rv/J ∧ rv/J ≤ C*y ∧ U^a/(C*y) ≤ g ∧ g ≤ C*U^a/y
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ hJ).mpr
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hC).mpr
    calc
      y*J ≤ (H*x)*A := mul_le_mul hyx hJV.2 hJ.le (by positivity)
      _ ≤ (H*(B*rv))*A := by gcongr
      _ = (B*H*A)*rv := by ring
      _ ≤ rv*C := by rw [mul_comm rv]; exact mul_le_mul_of_nonneg_right hBA hrv.le
  · apply (div_le_iff₀ hJ).mpr
    calc
      rv ≤ B*x := hr.2
      _ ≤ B*(H*y) := by gcongr
      _ ≤ B*(H*y)*(A*J) := le_mul_of_one_le_right (by positivity) hAJ
      _ = (B*H*A)*y*J := by ring
      _ ≤ C*y*J := by gcongr
  · apply (div_le_iff₀ (mul_pos hC hy)).mpr
    have hBH : B*H ≤ C := by linarith only [hB4, show 0 ≤ B*H by positivity]
    calc
      U^a ≤ U^ae := hshift.1
      _ ≤ B*x*g := hglow
      _ ≤ B*(H*y)*g := by gcongr
      _ = B*H*y*g := by ring
      _ ≤ C*y*g := by gcongr
      _ = g*(C*y) := by ring
  · apply (le_div_iff₀ hy).mpr
    calc
      g*y ≤ g*(H*x) := by gcongr
      _ = H*(x*g) := by ring
      _ ≤ H*(B*U^ae) := by gcongr
      _ ≤ H*(B*(4*U^a)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hshift.2 hB.le) (by positivity)
      _ = (4*B*H)*U^a := by ring
      _ ≤ C*U^a := by gcongr

end CriticalCollapse.RiiEps
