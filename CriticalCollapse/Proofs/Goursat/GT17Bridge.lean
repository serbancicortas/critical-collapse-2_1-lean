module

public import Mathlib
public import CriticalCollapse.Proofs.Calc.Schwarz
public import CriticalCollapse.Proofs.Goursat.Nonlinearity

@[expose] public section

/-!
# GT-17 bridge: slice calculus for `C¹` solutions of the reduced wave system

Analysis lemmas used by GT-17 ( L.613-624): the slice FTC
estimate, monotonicity of oriented integrals, and the Schwarz–Clairaut step (via the landed
`Calc.b0Schwarz_mixedPartials`) for `ℝ × ℝ × ℝ`-valued maps.
-/

namespace CriticalCollapse
namespace Goursat

open Set

/-- FTC estimate on a slice: if `f` has derivative `f' x` within `uIcc a b` at every point of
`uIcc a b` and `f'` is continuous there, then `‖f b - f a‖ ≤ |∫_a^b ‖f'‖|`. -/
lemma norm_sub_le_abs_integral_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f f' : ℝ → E} {a b : ℝ}
    (hf : ∀ x ∈ uIcc a b, HasDerivWithinAt f (f' x) (uIcc a b) x)
    (hf' : ContinuousOn f' (uIcc a b)) :
    ‖f b - f a‖ ≤ |∫ x in a..b, ‖f' x‖| := by
  have hcont : ContinuousOn f (uIcc a b) := fun x hx => (hf x hx).continuousWithinAt
  have hint : IntervalIntegrable f' MeasureTheory.volume a b := hf'.intervalIntegrable
  have hderiv : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt f (f' x) (Ioi x) x := by
    intro x hx
    have hmem : uIcc a b ∈ nhds x := by
      rw [uIcc]; exact Icc_mem_nhds hx.1 hx.2
    exact ((hf x (Ioo_subset_Icc_self hx)).hasDerivAt hmem).hasDerivWithinAt
  rw [← intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont hderiv hint]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

/-- Monotonicity of oriented integrals of nonnegative functions: if `0 ≤ f ≤ g` on `uIcc a b`
and both are continuous there, then `|∫_a^b f| ≤ |∫_a^b g|`. -/
lemma abs_integral_mono_of_le {f g : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (uIcc a b))
    (hg : ContinuousOn g (uIcc a b)) (h0 : ∀ x ∈ uIcc a b, 0 ≤ f x)
    (hfg : ∀ x ∈ uIcc a b, f x ≤ g x) :
    |∫ x in a..b, f x| ≤ |∫ x in a..b, g x| := by
  rcases le_total a b with hab | hab
  · have hI : uIcc a b = Icc a b := uIcc_of_le hab
    rw [hI] at hf hg h0 hfg
    have h1 : 0 ≤ ∫ x in a..b, f x := intervalIntegral.integral_nonneg hab (fun x hx => h0 x hx)
    have h2 : ∫ x in a..b, f x ≤ ∫ x in a..b, g x :=
      intervalIntegral.integral_mono_on hab (hf.intervalIntegrable_of_Icc hab)
        (hg.intervalIntegrable_of_Icc hab) hfg
    rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]
    exact h2
  · have hI : uIcc a b = Icc b a := uIcc_of_ge hab
    rw [hI] at hf hg h0 hfg
    have h1 : 0 ≤ ∫ x in b..a, f x := intervalIntegral.integral_nonneg hab (fun x hx => h0 x hx)
    have h2 : ∫ x in b..a, f x ≤ ∫ x in b..a, g x :=
      intervalIntegral.integral_mono_on hab (hf.intervalIntegrable_of_Icc hab)
        (hg.intervalIntegrable_of_Icc hab) hfg
    have e : ∀ h : ℝ → ℝ, ∫ x in a..b, h x = -∫ x in b..a, h x := fun h =>
      intervalIntegral.integral_symm b a
    rw [e f, e g, abs_neg, abs_neg, abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]
    exact h2

/-- Component projections of `ℝ × ℝ × ℝ`. -/
lemma hasDerivWithinAt_comps {f : ℝ → ℝ × ℝ × ℝ} {f' : ℝ × ℝ × ℝ} {s : Set ℝ} {x : ℝ}
    (h : HasDerivWithinAt f f' s x) :
    HasDerivWithinAt (fun t => (f t).1) f'.1 s x ∧
    HasDerivWithinAt (fun t => (f t).2.1) f'.2.1 s x ∧
    HasDerivWithinAt (fun t => (f t).2.2) f'.2.2 s x :=
  ⟨h.fst, h.snd.fst, h.snd.snd⟩

/-- Schwarz–Clairaut for `ℝ × ℝ × ℝ`-valued maps on a product of intervals (componentwise
`Calc.b0Schwarz_mixedPartials`). -/
lemma schwarz_E3 {I J : Set ℝ} (hI : I.OrdConnected) (hJ : J.OrdConnected) (hJnt : J.Nontrivial)
    {g gu gv gvu : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hg : ContinuousOn g (I ×ˢ J)) (hgu_cont : ContinuousOn gu (I ×ˢ J))
    (hgv_cont : ContinuousOn gv (I ×ˢ J)) (hgvu_cont : ContinuousOn gvu (I ×ˢ J))
    (hgu : ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun s => g (s, p.2)) (gu p) I p.1)
    (hgv : ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun t => g (p.1, t)) (gv p) J p.2)
    (hgvu : ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun t => gu (p.1, t)) (gvu p) J p.2) :
    ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun s => gv (s, p.2)) (gvu p) I p.1 := by
  intro p hp
  have c1 := Calc.b0Schwarz_mixedPartials hI hJ hJnt (g := fun q => (g q).1)
    (gu := fun q => (gu q).1) (gv := fun q => (gv q).1) (gvu := fun q => (gvu q).1)
    (continuous_fst.comp_continuousOn hg) (continuous_fst.comp_continuousOn hgu_cont)
    (continuous_fst.comp_continuousOn hgv_cont) (continuous_fst.comp_continuousOn hgvu_cont)
    (fun q hq => (hasDerivWithinAt_comps (hgu q hq)).1)
    (fun q hq => (hasDerivWithinAt_comps (hgv q hq)).1)
    (fun q hq => (hasDerivWithinAt_comps (hgvu q hq)).1) p hp
  have c2 := Calc.b0Schwarz_mixedPartials hI hJ hJnt (g := fun q => (g q).2.1)
    (gu := fun q => (gu q).2.1) (gv := fun q => (gv q).2.1) (gvu := fun q => (gvu q).2.1)
    ((continuous_fst.comp continuous_snd).comp_continuousOn hg)
    ((continuous_fst.comp continuous_snd).comp_continuousOn hgu_cont)
    ((continuous_fst.comp continuous_snd).comp_continuousOn hgv_cont)
    ((continuous_fst.comp continuous_snd).comp_continuousOn hgvu_cont)
    (fun q hq => (hasDerivWithinAt_comps (hgu q hq)).2.1)
    (fun q hq => (hasDerivWithinAt_comps (hgv q hq)).2.1)
    (fun q hq => (hasDerivWithinAt_comps (hgvu q hq)).2.1) p hp
  have c3 := Calc.b0Schwarz_mixedPartials hI hJ hJnt (g := fun q => (g q).2.2)
    (gu := fun q => (gu q).2.2) (gv := fun q => (gv q).2.2) (gvu := fun q => (gvu q).2.2)
    ((continuous_snd.comp continuous_snd).comp_continuousOn hg)
    ((continuous_snd.comp continuous_snd).comp_continuousOn hgu_cont)
    ((continuous_snd.comp continuous_snd).comp_continuousOn hgv_cont)
    ((continuous_snd.comp continuous_snd).comp_continuousOn hgvu_cont)
    (fun q hq => (hasDerivWithinAt_comps (hgu q hq)).2.2)
    (fun q hq => (hasDerivWithinAt_comps (hgv q hq)).2.2)
    (fun q hq => (hasDerivWithinAt_comps (hgvu q hq)).2.2) p hp
  exact c1.prodMk (c2.prodMk c3)

end Goursat
end CriticalCollapse
