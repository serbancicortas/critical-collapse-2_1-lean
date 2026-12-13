module

public import CriticalCollapse.Proofs.Upg277.AreaLpTransport
public import CriticalCollapse.Proofs.Cxo269.HolderComposition

@[expose] public section
namespace CriticalCollapse.Upg277
open Set YClass

/-- Graph node H4-AREA: within-interval jet differentiation on a nondegenerate closed interval. -/
theorem h4Area_hasDerivWithinAt_iter {n j : ℕ} {a b x : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ n f (Icc a b)) (hab : a < b) (hj : j < n)
    (hx : x ∈ Icc a b) :
    HasDerivWithinAt (iteratedDerivWithin j f (Icc a b))
      (iteratedDerivWithin (j+1) f (Icc a b) x) (Icc a b) x := by
  rw [iteratedDerivWithin_succ]
  exact ((hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hj)
    (uniqueDiffOn_Icc hab)) x hx).hasDerivWithinAt

/-- Graph node H4-AREA, fourth-order chain at regular points
: differentiating the closed-interval third-order
chain formula needs only the physical third jet's derivative at the
given point. No C4 extension of the scalar across the matching point
or global ContDiff assumption is introduced. -/
theorem h4Area_comp_third_hasDerivWithinAt {a b c d x F4 : ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hcd : c < d) (hf : ContDiffOn ℝ 3 f (Icc c d))
    (hg : ContDiffOn ℝ 4 g (Icc a b)) (hm : MapsTo g (Icc a b) (Icc c d))
    (hx : x ∈ Icc a b)
    (hd : HasDerivWithinAt (iteratedDerivWithin 3 f (Icc c d)) F4 (Icc c d) (g x)) :
    HasDerivWithinAt (iteratedDerivWithin 3 (f ∘ g) (Icc a b))
      (F4*(derivWithin g (Icc a b) x)^4+
        6*iteratedDerivWithin 3 f (Icc c d) (g x)*(derivWithin g (Icc a b) x)^2*iteratedDerivWithin 2 g (Icc a b) x+
        3*iteratedDerivWithin 2 f (Icc c d) (g x)*(iteratedDerivWithin 2 g (Icc a b) x)^2+
        4*iteratedDerivWithin 2 f (Icc c d) (g x)*derivWithin g (Icc a b) x*iteratedDerivWithin 3 g (Icc a b) x+
        derivWithin f (Icc c d) (g x)*iteratedDerivWithin 4 g (Icc a b) x)
      (Icc a b) x := by
  let I := Icc a b
  let J := Icc c d
  let f1 := derivWithin f J
  let f2 := iteratedDerivWithin 2 f J
  let f3 := iteratedDerivWithin 3 f J
  let g1 := derivWithin g I
  let g2 := iteratedDerivWithin 2 g I
  let g3 := iteratedDerivWithin 3 g I
  let g4 := iteratedDerivWithin 4 g I
  have dg : HasDerivWithinAt g (g1 x) I x := (hg.differentiableOn (by norm_num) x hx).hasDerivWithinAt
  have df1 : HasDerivWithinAt (f1 ∘ g) (f2 (g x)*g1 x) I x := by
    simpa only [iteratedDerivWithin_one] using
      (h4Area_hasDerivWithinAt_iter hf hcd (j := 1) (by norm_num) (hm hx)).comp x dg hm
  have df2 : HasDerivWithinAt (f2 ∘ g) (f3 (g x)*g1 x) I x :=
    (h4Area_hasDerivWithinAt_iter hf hcd (j := 2) (by norm_num) (hm hx)).comp x dg hm
  have df3 : HasDerivWithinAt (f3 ∘ g) (F4*g1 x) I x := hd.comp x dg hm
  have dg1 : HasDerivWithinAt g1 (g2 x) I x := by
    simpa only [iteratedDerivWithin_one] using h4Area_hasDerivWithinAt_iter hg hab (j := 1) (by norm_num) hx
  have dg2 : HasDerivWithinAt g2 (g3 x) I x := h4Area_hasDerivWithinAt_iter hg hab (j := 2) (by norm_num) hx
  have dg3 : HasDerivWithinAt g3 (g4 x) I x := h4Area_hasDerivWithinAt_iter hg hab (j := 3) (by norm_num) hx
  let H := fun t => f3 (g t)*(g1 t)^3+3*f2 (g t)*g2 t*g1 t+f1 (g t)*g3 t
  have dh := ((df3.mul (dg1.pow 3)).add
    ((((df2.const_mul 3).mul dg2).mul dg1))).add (df1.mul dg3)
  have he : EqOn (iteratedDerivWithin 3 (f ∘ g) I) H I := by
    intro t ht
    simpa only [H,f1,f2,f3,g1,g2,g3,Function.comp_apply] using
      iteratedDerivWithin_comp_three (hf _ (hm ht)) ((hg.of_le (by norm_num : (3:WithTop ℕ∞) ≤ 4)) _ ht)
        (uniqueDiffOn_Icc hcd) (uniqueDiffOn_Icc hab) ht hm
  have dh' : HasDerivWithinAt H
      (F4*(g1 x)^4+6*f3 (g x)*(g1 x)^2*g2 x+3*f2 (g x)*(g2 x)^2+
        4*f2 (g x)*g1 x*g3 x+f1 (g x)*g4 x) I x := by
    convert dh using 1
    · funext t
      rfl
    · dsimp only [Function.comp_apply,Pi.add_apply,Pi.mul_apply,Pi.pow_apply]
      ring
  exact dh'.congr he (he hx)

end CriticalCollapse.Upg277
