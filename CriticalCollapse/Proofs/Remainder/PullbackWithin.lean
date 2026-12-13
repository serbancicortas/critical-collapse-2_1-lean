module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.Remainder
open Set

/-- Graph node R1F-INIT#V-form (REGION-I-FOURTH L303–306):
the third-order Leibniz and chain-rule formula for v' times g composed
with v, with within-domain derivatives, including closed chart endpoints. -/
theorem pullback_third_within {I O : Set ℝ} (hI : UniqueDiffOn ℝ I) (hO : UniqueDiffOn ℝ O)
    {v g : ℝ → ℝ} (hv : ContDiffOn ℝ 4 v I) (hg : ContDiffOn ℝ 3 g O)
    (hmap : MapsTo v I O) {x : ℝ} (hx : x ∈ I) :
    let Di := fun f : ℝ → ℝ => derivWithin f I
    let Dg := fun f : ℝ → ℝ => derivWithin f O
    iteratedDerivWithin 3 (fun t => Di v t*g (v t)) I x =
      iteratedDerivWithin 4 v I x*g (v x)+
      (4*Di v x*iteratedDerivWithin 3 v I x+3*(iteratedDerivWithin 2 v I x)^2)*Dg g (v x)+
      6*(Di v x)^2*iteratedDerivWithin 2 v I x*iteratedDerivWithin 2 g O (v x)+
      (Di v x)^4*iteratedDerivWithin 3 g O (v x) := by
  intro Di Dg
  have hv1 : ContDiffOn ℝ 3 (Di v) I := hv.derivWithin hI (by norm_num)
  have hv2 : ContDiffOn ℝ 2 (Di (Di v)) I := hv1.derivWithin hI (by norm_num)
  have hv3 : ContDiffOn ℝ 1 (Di (Di (Di v))) I := hv2.derivWithin hI (by norm_num)
  have hg1 : ContDiffOn ℝ 2 (Dg g) O := hg.derivWithin hO (by norm_num)
  have hg2 : ContDiffOn ℝ 1 (Dg (Dg g)) O := hg1.derivWithin hO (by norm_num)
  have dv (t : ℝ) (ht : t ∈ I) := (hv.differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have dv1 (t : ℝ) (ht : t ∈ I) := (hv1.differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have dv2 (t : ℝ) (ht : t ∈ I) := (hv2.differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have dv3 (t : ℝ) (ht : t ∈ I) := (hv3.differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have dg (t : ℝ) (ht : t ∈ I) :=
    (hg.differentiableOn (by norm_num) (v t) (hmap ht)).hasDerivWithinAt.comp t (dv t ht) hmap
  have dg1 (t : ℝ) (ht : t ∈ I) :=
    (hg1.differentiableOn (by norm_num) (v t) (hmap ht)).hasDerivWithinAt.comp t (dv t ht) hmap
  have dg2 (t : ℝ) (ht : t ∈ I) :=
    (hg2.differentiableOn (by norm_num) (v t) (hmap ht)).hasDerivWithinAt.comp t (dv t ht) hmap
  have e1 : EqOn (Di (fun t => Di v t*g (v t)))
      (fun t => Di (Di v) t*g (v t)+(Di v t)^2*Dg g (v t)) I := by
    intro t ht
    convert ((dv1 t ht).mul (dg t ht)).derivWithin (hI t ht) using 1 <;>
      simp only [Pi.mul_def, Pi.add_def, Pi.pow_apply, Function.comp_def] <;>
      first | rfl | (solve | ring) | (congr 1 <;> ext z <;> ring)
  have e2 : EqOn (Di (Di (fun t => Di v t*g (v t))))
      (fun t => Di (Di (Di v)) t*g (v t)+
        3*Di v t*Di (Di v) t*Dg g (v t)+
        (Di v t)^3*Dg (Dg g) (v t)) I := by
    intro t ht
    change derivWithin (Di (fun t => Di v t*g (v t))) I t = _
    rw [derivWithin_congr e1 (e1 ht)]
    convert (((dv2 t ht).mul (dg t ht)).add
      (((dv1 t ht).pow 2).mul (dg1 t ht))).derivWithin (hI t ht) using 1 <;>
      simp only [Pi.mul_def, Pi.add_def, Pi.pow_apply, Function.comp_def] <;>
      first | rfl | (solve | ring) | (congr 1 <;> ext z <;> ring)
  rw [show iteratedDerivWithin 3 (fun t => Di v t*g (v t)) I x =
    Di (Di (Di (fun t => Di v t*g (v t)))) x by
      simp only [iteratedDerivWithin_succ, iteratedDerivWithin_zero, Di]]
  change derivWithin (Di (Di (fun t => Di v t*g (v t)))) I x = _
  rw [derivWithin_congr e2 (e2 hx)]
  have H := ((((dv3 x hx).mul (dg x hx)).add
    ((((dv1 x hx).const_mul 3).mul (dv2 x hx)).mul (dg1 x hx))).add
    (((dv1 x hx).pow 3).mul (dg2 x hx))).derivWithin (hI x hx)
  simp only [iteratedDerivWithin_succ, iteratedDerivWithin_zero] at *
  dsimp only [Di,Dg] at *
  convert H using 1 <;>
      simp only [Pi.mul_def, Pi.add_def, Pi.pow_apply, Function.comp_def] <;>
      first | rfl | (solve | ring) | (congr 1 <;> ext z <;> ring)


end CriticalCollapse.Remainder
