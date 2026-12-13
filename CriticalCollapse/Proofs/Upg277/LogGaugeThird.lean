module

public import CriticalCollapse.Proofs.Upg277.AreaFourthChain
public import CriticalCollapse.Proofs.Upg277.InverseHolderBound

@[expose] public section
namespace CriticalCollapse.Upg277
open Set YClass ZClass Cxt273 CextO2
open scoped ENNReal

/-- Graph node C3-UPG(iv),,619–622: the additive lapse
coordinate term uses the fourth chart jet only linearly. This exact
third within-derivative formula needs C4 solely on the chart interval. -/
theorem c3Upg_logGauge_third_formula {b : ℝ} {G : ℝ → ℝ}
    (hb : 0 < b) (hG : ContDiffOn ℝ 4 G (Icc 0 b))
    (hp : ∀ x ∈ Icc 0 b, 0 < derivWithin G (Icc 0 b) x)
    {x : ℝ} (hx : x ∈ Icc 0 b) :
    iteratedDerivWithin 3 (fun t => Real.log (derivWithin G (Icc 0 b) t)) (Icc 0 b) x =
      iteratedDerivWithin 4 G (Icc 0 b) x*(derivWithin G (Icc 0 b) x)⁻¹-
      3*iteratedDerivWithin 2 G (Icc 0 b) x*iteratedDerivWithin 3 G (Icc 0 b) x*
        (derivWithin G (Icc 0 b) x)⁻¹^2+
      2*(iteratedDerivWithin 2 G (Icc 0 b) x)^3*(derivWithin G (Icc 0 b) x)⁻¹^3 := by
  let I := Icc 0 b
  let p := derivWithin G I
  let s := iteratedDerivWithin 2 G I
  let q := iteratedDerivWithin 3 G I
  let z := iteratedDerivWithin 4 G I
  let L := fun t => Real.log (p t)
  let F := fun t => s t*(p t)⁻¹
  let H := fun t => q t*(p t)⁻¹-(s t)^2*(p t)⁻¹^2
  have hI := uniqueDiffOn_Icc hb
  have dp (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt p (s t) I t := by
    simpa only [iteratedDerivWithin_one] using hasDerivWithinAt_iter hG hb (j := 1) (by norm_num) ht
  have ds (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt s (q t) I t :=
    hasDerivWithinAt_iter hG hb (j := 2) (by norm_num) ht
  have dq (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt q (z t) I t :=
    hasDerivWithinAt_iter hG hb (j := 3) (by norm_num) ht
  have dL (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt L (F t) I t := by
    simpa only [L,F,div_eq_mul_inv] using (dp t ht).log (hp t ht).ne'
  have e1 : EqOn (derivWithin L I) F I := fun t ht => (dL t ht).derivWithin (hI t ht)
  have dF (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt F (H t) I t := by
    convert (ds t ht).mul ((dp t ht).inv (hp t ht).ne') using 1
    simp only [H,Pi.inv_apply]
    ring
  have e2 : EqOn (iteratedDerivWithin 2 L I) H I := by
    intro t ht
    rw [iteratedDerivWithin_succ (n := 1),iteratedDerivWithin_one,
      derivWithin_congr e1 (e1 ht)]
    exact (dF t ht).derivWithin (hI t ht)
  have dH : HasDerivWithinAt H
      (z x*(p x)⁻¹-3*s x*q x*(p x)⁻¹^2+2*(s x)^3*(p x)⁻¹^3) I x := by
    convert ((dq x hx).mul ((dp x hx).inv (hp x hx).ne')).sub
      (((ds x hx).pow 2).mul (((dp x hx).inv (hp x hx).ne').pow 2)) using 1
    simp only [Pi.pow_apply,Pi.inv_apply]
    ring
  rw [iteratedDerivWithin_succ (n := 2),derivWithin_congr e2 (e2 hx)]
  exact dH.derivWithin (hI x hx)

end CriticalCollapse.Upg277
