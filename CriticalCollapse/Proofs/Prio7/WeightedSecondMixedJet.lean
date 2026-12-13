module

public import CriticalCollapse.Proofs.Ria279.E6Point

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull Ria279 Cont180 Rij276

/-- R63B-4 K5a (RR-63B-STEPS §5.2). The closed-domain second
scalar error bounds also give the mixed derivative of the actual
weighted scalar at positive radius. -/
theorem r63b4_weightedSecondMixedJet {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} {U V X Z A M J B : ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D) (hf : ContDiffOn ℝ 3 f D)
    (hp : p ∈ D) (hR : 0 < r p)
    (hU : 0 ≤ U) (hV : 0 < V) (hX : 0 ≤ X) (hZ : 0 ≤ Z)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hJ : 0 ≤ J) (hB : 0 ≤ B)
    (hZT : Z ≤ X/V) (hs1 : (r p)^2*X ≤ 1) (hs2 : r p*U*Z*V ≤ 1)
    (hf₀ : |f p| ≤ A*min ((r p)^3*Z) ((r p)^2*Z*V))
    (hfU : |partialU D f p| ≤ A*min ((r p)^2*Z) (r p*Z*V))
    (hfV : |partialV D f p| ≤ A*(r p)^2*Z)
    (hfUV : |partialU D (partialV D f) p| ≤ A*r p*Z)
    (hfVV : |partialV D (partialV D f) p| ≤ B*r p*X/V)
    (hfUVV : |partialU D (partialV D (partialV D f)) p| ≤ B*X/V)
    (hrv : |partialV D r p| ≤ 1) (hru : |partialU D r p| ≤ 1)
    (hruv : |partialU D (partialV D r) p| ≤ M*r p*X)
    (hrvv : |partialV D (partialV D r) p| ≤ J*r p*X*U/V)
    (hruvv : |partialU D (partialV D (partialV D r)) p| ≤ J*X*U/V) :
    |partialU D (partialV D (partialV D (fun q => Real.sqrt (r q)*f q))) p| ≤
      ((3/2)*B+4*A+2*M*A+3*J*A)*Real.sqrt (r p)*X/V := by
  let s := Real.sqrt (r p)
  have hS : 0 < s := Real.sqrt_pos.mpr hR
  have hS2 : s*s = r p := by simpa only [pow_two] using Real.sq_sqrt hR.le
  have dR := hr.differentiableOn (by norm_num) p hp
  have hfvv := contDiffOn_partialV (n := 1) (contDiffOn_partialV (n := 2) hf hD) hD
  have dF := hfvv.differentiableOn one_ne_zero p hp
  have ht : |partialU D (fun q => Real.sqrt (r q)*partialV D (partialV D f) q) p| ≤
      ((3/2)*B)*s*X/V := by
    rw [partialU_mul (hD p hp) (dR.sqrt hR.ne') dF,partialU_sqrt (hD p hp) dR hR.ne']
    exact (abs_add_le _ _).trans (by
      rw [abs_mul,abs_mul,abs_div,abs_of_pos (by positivity : 0 < 2*s),abs_of_pos hS]
      calc
        _ ≤ (1/(2*s))*(B*r p*X/V)+s*(B*X/V) := by
          apply add_le_add
          · exact mul_le_mul (div_le_div_of_nonneg_right hru (by positivity)) hfVV
              (abs_nonneg _) (by positivity)
          · exact mul_le_mul_of_nonneg_left hfUVV hS.le
        _ = _ := by rw [← hS2]; field_simp <;> ring)
  have hsplit {t x y : ℝ} (h : t ≤ A*min x y) :
      t ≤ A*x ∧ t ≤ A*y :=
    ⟨h.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hA),
      h.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hA)⟩
  apply c2phiMain_weightedThird_pointwise hD hr hf hp hR hU hV hX hZ hA hM hJ
    (by positivity : 0 ≤ (3/2)*B) hZT hs1 hs2 ht
  · simpa only [mul_assoc] using (hsplit hf₀).1
  · simpa only [mul_assoc] using (hsplit hf₀).2
  · exact hfV
  · simpa only [mul_assoc] using (hsplit hfU).1
  · simpa only [mul_assoc] using (hsplit hfU).2
  · exact hfUV
  · exact hrv
  · exact hru
  · exact hruv
  · exact hrvv
  · exact hruvv

end CriticalCollapse.Prio7
