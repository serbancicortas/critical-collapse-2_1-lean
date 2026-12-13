module

public import CriticalCollapse.Proofs.Upg277.LogGaugeThird

@[expose] public section
namespace CriticalCollapse.Upg277
open Set YClass ZClass Cxt273

/-- Graph node C3-UPG(iv), low and top logarithmic slope jets
(619–622): the first two log-slope jets depend
only on the positive slope and C3 chart cap; the third is affine in
the chart fourth jet. All derivatives are within the closed interval. -/
theorem c3Upg_logGauge_sup_bounds {b c B T : ℝ} {G : ℝ → ℝ}
    (hb : 0 < b) (hc : 0 < c) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hG : ContDiffOn ℝ 4 G (Icc 0 b))
    (hcap : ∀ x ∈ Icc 0 b, c ≤ derivWithin G (Icc 0 b) x ∧
      |iteratedDerivWithin 2 G (Icc 0 b) x| ≤ B ∧
      |iteratedDerivWithin 3 G (Icc 0 b) x| ≤ B ∧
      |iteratedDerivWithin 4 G (Icc 0 b) x| ≤ T) :
    let J := fun x => Real.log (derivWithin G (Icc 0 b) x)
    (∀ x ∈ Icc 0 b, |iteratedDerivWithin 1 J (Icc 0 b) x| ≤ B*c⁻¹) ∧
    (∀ x ∈ Icc 0 b, |iteratedDerivWithin 2 J (Icc 0 b) x| ≤ B*c⁻¹+B^2*c⁻¹^2) ∧
    (∀ x ∈ Icc 0 b, |iteratedDerivWithin 3 J (Icc 0 b) x| ≤
      T*c⁻¹+3*B^2*c⁻¹^2+2*B^3*c⁻¹^3) := by
  dsimp only
  let I := Icc 0 b
  let p := derivWithin G I
  let s := iteratedDerivWithin 2 G I
  let q := iteratedDerivWithin 3 G I
  let J := fun x => Real.log (p x)
  have hI := uniqueDiffOn_Icc hb
  have hci : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  have hp (x : ℝ) (hx : x ∈ I) : 0 < p x := hc.trans_le (hcap x hx).1
  have hi (x : ℝ) (hx : x ∈ I) : (p x)⁻¹ ≤ c⁻¹ := (inv_le_inv₀ (hp x hx) hc).mpr (hcap x hx).1
  have dp (x : ℝ) (hx : x ∈ I) : HasDerivWithinAt p (s x) I x := by
    simpa only [iteratedDerivWithin_one] using hasDerivWithinAt_iter hG hb (j := 1) (by norm_num) hx
  have ds (x : ℝ) (hx : x ∈ I) : HasDerivWithinAt s (q x) I x := hasDerivWithinAt_iter hG hb (j := 2) (by norm_num) hx
  have e1 : EqOn (iteratedDerivWithin 1 J I) (fun x => s x*(p x)⁻¹) I := by
    intro x hx
    simpa only [iteratedDerivWithin_one,J,div_eq_mul_inv] using ((dp x hx).log (hp x hx).ne').derivWithin (hI x hx)
  have e2 : EqOn (iteratedDerivWithin 2 J I) (fun x => q x*(p x)⁻¹-(s x)^2*(p x)⁻¹^2) I := by
    intro x hx
    rw [iteratedDerivWithin_succ (n := 1),derivWithin_congr e1 (e1 hx)]
    convert ((ds x hx).mul ((dp x hx).inv (hp x hx).ne')).derivWithin (hI x hx) using 1
    simp only [Pi.inv_apply]
    ring
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have hppos := hp x hx
    rw [e1 hx,abs_mul,abs_inv,abs_of_pos (hp x hx)]
    exact mul_le_mul (hcap x hx).2.1 (hi x hx) (by positivity) hB
  · intro x hx
    have hppos := hp x hx
    rw [e2 hx]
    calc _ ≤ |q x*(p x)⁻¹|+|(s x)^2*(p x)⁻¹^2| := abs_sub _ _
         _ = |q x| *(p x)⁻¹+|s x|^2*(p x)⁻¹^2 := by simp only [abs_mul,abs_pow,abs_inv,abs_of_pos (hp x hx)]
         _ ≤ _ := by gcongr <;> first | exact (hcap x hx).2.2.1 | exact (hcap x hx).2.1 | exact hi x hx | positivity | assumption | exact (hcap x hx).1
  · intro x hx
    have hppos := hp x hx
    rw [c3Upg_logGauge_third_formula hb hG hp hx]
    calc _ ≤ |iteratedDerivWithin 4 G I x*(p x)⁻¹|+|3*s x*q x*(p x)⁻¹^2|+|2*(s x)^3*(p x)⁻¹^3| :=
          (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
         _ = |iteratedDerivWithin 4 G I x| *(p x)⁻¹+3*|s x| *|q x| *(p x)⁻¹^2+2*|s x|^3*(p x)⁻¹^3 := by
           simp only [abs_mul,abs_pow,abs_inv,abs_of_pos (hp x hx)]
           norm_num
         _ ≤ T*c⁻¹+3*B*B*c⁻¹^2+2*B^3*c⁻¹^3 := by
           gcongr <;> first | exact (hcap x hx).2.2.2 | exact (hcap x hx).2.2.1 | exact (hcap x hx).2.1 | exact hi x hx | positivity | assumption | exact (hcap x hx).1
         _ = _ := by ring

end CriticalCollapse.Upg277
