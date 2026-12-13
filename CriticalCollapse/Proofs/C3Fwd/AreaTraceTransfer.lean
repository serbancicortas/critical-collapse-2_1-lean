module

public import CriticalCollapse.Proofs.Cxo269.HolderComposition
public import CriticalCollapse.Proofs.Upg277.AreaFourthChain
public import CriticalCollapse.Proofs.Upg277.AreaLpTransport
public import CriticalCollapse.Proofs.Upg277.ForwardSource
public import CriticalCollapse.Proofs.Upg277.InteriorSmoothInverse
public import CriticalCollapse.Proofs.Upg277.WeakPasting
public import Mathlib

@[expose] public section
namespace CriticalCollapse.C3Fwd

-- Adapted from Upg277/AreaACTransport.lean.
section
open Upg277
open Set MeasureTheory intervalIntegral

/-- Graph node H4-AREA, absolute-continuity coordinate transport
: composition with a positive C1 interval
chart preserves absolute continuity. The proof uses the exact
change-of-variables formula and the integral representation, so no
pointwise chain rule on a null exceptional set is assumed. -/
theorem h4Area_ac_comp_of_pos_deriv {a b : ℝ} {g f : ℝ → ℝ}
    (hab : a < b) (hg : ContDiffOn ℝ 1 g (Icc a b))
    (hpos : ∀ x ∈ Icc a b, 0 < derivWithin g (Icc a b) x)
    (hf : AbsolutelyContinuousOnInterval f (g a) (g b)) :
    AbsolutelyContinuousOnInterval (f ∘ g) a b := by
  let I := Icc a b
  let g' := derivWithin g I
  let Q := fun x => deriv f (g x)*g' x
  have hI := uniqueDiffOn_Icc hab
  have hdif := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
    (show I.Nontrivial from ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩) hg (by norm_num) hpos
  have hgab : g a < g b := hdif.strictMonoOn ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab
  have hsource : IntegrableOn (deriv f) (Icc (g a) (g b)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hgab.le).mp hf.intervalIntegrable_deriv
  have hcomp := h4Area_integrable_comp_of_pos_deriv hab hg hpos hsource
  have hcont : ContinuousOn g' I :=
    (hg.derivWithin hI (show (0:WithTop ℕ∞)+1 ≤ 1 by norm_num)).continuousOn
  have hQi : IntervalIntegrable Q volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
      (hcomp.mul_continuousOn hcont isCompact_Icc)
  have he : EqOn (fun x => f (g a)+∫ t in a..x, Q t) (f ∘ g) (uIcc a b) := by
    intro x hx
    rw [uIcc_of_le hab.le] at hx
    by_cases hax : a=x
    · subst x
      simp
    have hax' : a < x := lt_of_le_of_ne hx.1 hax
    have hsub : Icc a x ⊆ I := Icc_subset_Icc le_rfl hx.2
    have hgc : ContinuousOn g (uIcc a x) := by
      rw [uIcc_of_le hax'.le]
      exact hg.continuousOn.mono hsub
    have hd : ∀ t ∈ Ioo (min a x) (max a x), HasDerivAt g (g' t) t := by
      intro t ht
      rw [min_eq_left hax'.le,max_eq_right hax'.le] at ht
      exact ((hg.differentiableOn (by norm_num)) t (hsub ⟨ht.1.le,ht.2.le⟩)).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds ht.1 (ht.2.trans_le hx.2))
    have hp : ∀ t ∈ Ioo (min a x) (max a x), 0 ≤ g' t := by
      intro t ht
      rw [min_eq_left hax'.le,max_eq_right hax'.le] at ht
      exact (hpos t (hsub ⟨ht.1.le,ht.2.le⟩)).le
    have hchange := integral_comp_mul_deriv_of_deriv_nonneg (g := deriv f) hgc hd hp
    have hgax : g a ≤ g x := hdif.strictMonoOn.monotoneOn ⟨le_rfl,hab.le⟩ hx hx.1
    have hgxb : g x ≤ g b := hdif.strictMonoOn.monotoneOn hx ⟨hab.le,le_rfl⟩ hx.2
    have hfac := hf.mono (by
      rw [uIcc_of_le hgax,uIcc_of_le hgab.le]
      exact Icc_subset_Icc le_rfl hgxb)
    change f (g a)+(∫ t in a..x, Q t)=f (g x)
    change (∫ t in a..x, Q t)=_ at hchange
    rw [hchange,hfac.integral_deriv_eq_sub]
    ring
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => f (g a)) a b :=
    (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ => f (g a)) (uIcc a b)).absolutelyContinuousOnInterval
  exact (hc.add (hQi.absolutelyContinuousOnInterval_intervalIntegral (by simp))).congr he
end

-- Adapted from Upg277/AreaThirdAC.lean.
section
open Upg277
open Set

/-- Graph node H4-AREA, actual order-three chain under the radius
inverse: a matched C3 scalar whose third
jet is AC keeps an AC third jet under a positive C4 coordinate map.
The source third-order chain formula is used on the closed intervals,
with all derivatives taken within those intervals. -/
theorem h4Area_third_ac_comp {a b c d : ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hcd : c < d) (hf : ContDiffOn ℝ 3 f (Icc c d))
    (hg : ContDiffOn ℝ 4 g (Icc a b)) (hm : MapsTo g (Icc a b) (Icc c d))
    (hpos : ∀ x ∈ Icc a b, 0 < derivWithin g (Icc a b) x)
    (hfac : AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 f (Icc c d)) c d) :
    ContDiffOn ℝ 3 (f ∘ g) (Icc a b) ∧
      AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 (f ∘ g) (Icc a b)) a b := by
  let I := Icc a b
  let J := Icc c d
  have hI := uniqueDiffOn_Icc hab
  have hJ := uniqueDiffOn_Icc hcd
  have hg1 : ContDiffOn ℝ 1 g I := hg.of_le (by norm_num)
  have hg3 : ContDiffOn ℝ 3 g I := hg.of_le (by norm_num)
  have hp : ContDiffOn ℝ 1 (derivWithin g I) I :=
    hg.derivWithin hI (show (1:WithTop ℕ∞)+1 ≤ 4 by norm_num)
  have hg2 : ContDiffOn ℝ 1 (iteratedDerivWithin 2 g I) I :=
    ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hI).mp hg3).2
  have hgD3 : ContDiffOn ℝ 1 (iteratedDerivWithin 3 g I) I :=
    ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hI).mp hg).2
  have hf2 : ContDiffOn ℝ 1 (iteratedDerivWithin 2 f J) J :=
    ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hJ).mp hf).2
  have hf1 : ContDiffOn ℝ 1 (derivWithin f J) J := hf.derivWithin hJ (by norm_num)
  let q := iteratedDerivWithin 3 f J ∘ g
  let p := fun x => (derivWithin g I x)^3
  let z := fun x => 3*iteratedDerivWithin 2 f J (g x)*iteratedDerivWithin 2 g I x*derivWithin g I x+
    derivWithin f J (g x)*iteratedDerivWithin 3 g I x
  have hq : AbsolutelyContinuousOnInterval q a b := h4Area_ac_comp_of_pos_deriv hab hg1 hpos
    (hfac.mono (by
      rw [uIcc_of_le hcd.le]
      exact uIcc_subset_Icc (hm ⟨le_rfl,hab.le⟩) (hm ⟨hab.le,le_rfl⟩)))
  have hpc : ContDiffOn ℝ 1 p I := hp.pow 3
  have hzc : ContDiffOn ℝ 1 z I :=
    (((contDiffOn_const.mul (hf2.comp hg1 hm)).mul hg2).mul hp).add
      ((hf1.comp hg1 hm).mul hgD3)
  have hpac : AbsolutelyContinuousOnInterval p a b :=
    (show ContDiffOn ℝ 1 p (uIcc a b) by simpa only [uIcc_of_le hab.le] using hpc).absolutelyContinuousOnInterval
  have hzac : AbsolutelyContinuousOnInterval z a b :=
    (show ContDiffOn ℝ 1 z (uIcc a b) by simpa only [uIcc_of_le hab.le] using hzc).absolutelyContinuousOnInterval
  refine ⟨hf.comp hg3 hm,((hq.fun_mul hpac).add hzac).congr ?_⟩
  intro x hx
  rw [uIcc_of_le hab.le] at hx
  symm
  change iteratedDerivWithin 3 (f ∘ g) I x =
    iteratedDerivWithin 3 f J (g x)*(derivWithin g I x)^3+
      (3*iteratedDerivWithin 2 f J (g x)*iteratedDerivWithin 2 g I x*derivWithin g I x+
        derivWithin f J (g x)*iteratedDerivWithin 3 g I x)
  simpa only [add_assoc] using
    iteratedDerivWithin_comp_three (hf _ (hm hx)) (hg3 _ hx) hJ hI hx hm
end

-- Adapted from Upg277/AreaFourthLp.lean.
section
open Upg277
open Set MeasureTheory
open scoped ENNReal

/-- Graph node H4-AREA: continuous lower-order coordinate terms on a fixed compact interval
belong to every Lp, without any epsilon-uniform bound assertion. -/
theorem h4Area_memLp_of_continuousOn {a b : ℝ} {p : ℝ≥0∞} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) : MemLp f p (volume.restrict (Icc a b)) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  apply (memLp_const (μ := volume.restrict (Icc a b)) (p := p) |C|).of_le
    (hf.aestronglyMeasurable measurableSet_Icc)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  simpa only [Real.norm_eq_abs,abs_abs] using (hC x hx).trans (le_abs_self C)

/-- Graph node H4-AREA,: the fourth composition chain
has the physical fourth jet's sharp Lp range. Every other term is
continuous by the matched C3 scalar and the C4 positive radius chart. -/
theorem h4Area_fourthChain_memLp {a b c d p : ℝ} {f g F4 : ℝ → ℝ}
    (hab : a < b) (hcd : c < d) (hp : 0 < p)
    (hf : ContDiffOn ℝ 3 f (Icc c d)) (hg : ContDiffOn ℝ 4 g (Icc a b))
    (hm : MapsTo g (Icc a b) (Icc c d))
    (hpos : ∀ x ∈ Icc a b, 0 < derivWithin g (Icc a b) x)
    (hF1 : IntegrableOn F4 (Icc (g a) (g b)))
    (hFp : MemLp F4 (ENNReal.ofReal p) (volume.restrict (Icc (g a) (g b)))) :
    MemLp (fun x => F4 (g x)*(derivWithin g (Icc a b) x)^4+
      6*iteratedDerivWithin 3 f (Icc c d) (g x)*(derivWithin g (Icc a b) x)^2*iteratedDerivWithin 2 g (Icc a b) x+
      3*iteratedDerivWithin 2 f (Icc c d) (g x)*(iteratedDerivWithin 2 g (Icc a b) x)^2+
      4*iteratedDerivWithin 2 f (Icc c d) (g x)*derivWithin g (Icc a b) x*iteratedDerivWithin 3 g (Icc a b) x+
      derivWithin f (Icc c d) (g x)*iteratedDerivWithin 4 g (Icc a b) x)
      (ENNReal.ofReal p) (volume.restrict (Icc a b)) := by
  let I := Icc a b
  let J := Icc c d
  have hI := uniqueDiffOn_Icc hab
  have hJ := uniqueDiffOn_Icc hcd
  have f1 : ContinuousOn (derivWithin f J ∘ g) I :=
    (hf.derivWithin hJ (show (0:WithTop ℕ∞)+1 ≤ 3 by norm_num)).continuousOn.comp hg.continuousOn hm
  have f2 : ContinuousOn (iteratedDerivWithin 2 f J ∘ g) I :=
    (hf.continuousOn_iteratedDerivWithin (by norm_num) hJ).comp hg.continuousOn hm
  have f3 : ContinuousOn (iteratedDerivWithin 3 f J ∘ g) I :=
    (hf.continuousOn_iteratedDerivWithin (by norm_num) hJ).comp hg.continuousOn hm
  have g1 : ContinuousOn (derivWithin g I) I :=
    (hg.derivWithin hI (show (0:WithTop ℕ∞)+1 ≤ 4 by norm_num)).continuousOn
  have g2 : ContinuousOn (iteratedDerivWithin 2 g I) I := hg.continuousOn_iteratedDerivWithin (by norm_num) hI
  have g3 : ContinuousOn (iteratedDerivWithin 3 g I) I := hg.continuousOn_iteratedDerivWithin (by norm_num) hI
  have g4 : ContinuousOn (iteratedDerivWithin 4 g I) I := hg.continuousOn_iteratedDerivWithin (by norm_num) hI
  have hmain := h4Area_memLp_comp_of_pos_deriv hab (hg.of_le (by norm_num)) hpos hp hF1 hFp
  have hcoef : MemLp (fun x => (derivWithin g I x)^4) ⊤ (volume.restrict I) :=
    h4Area_memLp_of_continuousOn (g1.pow 4)
  have ht1 : MemLp (fun x => F4 (g x)*(derivWithin g I x)^4) (ENNReal.ofReal p) (volume.restrict I) :=
    hmain.mul hcoef
  have ht2 := h4Area_memLp_of_continuousOn (p := ENNReal.ofReal p) ((((continuousOn_const (c := (6:ℝ))).mul f3).mul (g1.pow 2)).mul g2)
  have ht3 := h4Area_memLp_of_continuousOn (p := ENNReal.ofReal p) (((continuousOn_const (c := (3:ℝ))).mul f2).mul (g2.pow 2))
  have ht4 := h4Area_memLp_of_continuousOn (p := ENNReal.ofReal p) ((((continuousOn_const (c := (4:ℝ))).mul f2).mul g1).mul g3)
  have ht5 := h4Area_memLp_of_continuousOn (p := ENNReal.ofReal p) (f1.mul g4)
  exact (((ht1.add ht2).add ht3).add ht4).add ht5
end

-- Adapted from Upg277/AreaSobolevTransport.lean.
section
open Upg277
open Set MeasureTheory
open scoped ENNReal

/-- Graph node H4-AREA,: a matched physical C3 scalar
with AC third jet and physical fourth derivative in Lp retains these
properties in a positive C4 radius coordinate. The exceptional matching
point has at most one inverse image, whose nullity is proved internally.
All regularity and derivatives are within the displayed intervals. -/
theorem h4Area_sobolev_comp {a b c d p : ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hcd : c < d) (hp : 0 < p)
    (hf : ContDiffOn ℝ 3 f (Icc c d)) (hg : ContDiffOn ℝ 4 g (Icc a b))
    (hm : MapsTo g (Icc a b) (Icc c d))
    (hpos : ∀ x ∈ Icc a b, 0 < derivWithin g (Icc a b) x)
    (hfac : AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 f (Icc c d)) c d)
    (hd : ∀ t ∈ Icc c d, t ≠ 0 → HasDerivWithinAt
      (iteratedDerivWithin 3 f (Icc c d))
      (iteratedDerivWithin 4 f (Icc c d) t) (Icc c d) t)
    (hF1 : IntegrableOn (iteratedDerivWithin 4 f (Icc c d)) (Icc c d))
    (hFp : MemLp (iteratedDerivWithin 4 f (Icc c d)) (ENNReal.ofReal p)
      (volume.restrict (Icc c d))) :
    ContDiffOn ℝ 3 (f ∘ g) (Icc a b) ∧
    AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 (f ∘ g) (Icc a b)) a b ∧
    MemLp (iteratedDerivWithin 4 (f ∘ g) (Icc a b)) (ENNReal.ofReal p)
      (volume.restrict (Icc a b)) := by
  have hsub : Icc (g a) (g b) ⊆ Icc c d := Icc_subset_Icc (hm ⟨le_rfl,hab.le⟩).1 (hm ⟨hab.le,le_rfl⟩).2
  have hLp := h4Area_fourthChain_memLp hab hcd hp hf hg hm hpos
    (hF1.mono_set hsub) (hFp.mono_measure (Measure.restrict_mono hsub le_rfl))
  obtain ⟨hc,hac⟩ := h4Area_third_ac_comp hab hcd hf hg hm hpos hfac
  refine ⟨hc,hac,hLp.ae_eq ?_⟩
  have hmono := Model2.strictMonoOn_of_derivWithin_pos ordConnected_Icc hg.continuousOn hpos
  have hbad : {x | x ∈ Icc a b ∧ g x=0}.Subsingleton := by
    intro x hx y hy
    exact hmono.injOn hx.1 hy.1 (hx.2.trans hy.2.symm)
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (hbad.countable.ae_notMem volume)] with x hx hx0
  have hz : g x ≠ 0 := fun he => hx0 ⟨hx,he⟩
  have hder := h4Area_comp_third_hasDerivWithinAt hab hcd hf hg hm hx (hd _ (hm hx) hz)
  symm
  rw [iteratedDerivWithin_succ (n := 3) (f := f ∘ g) (s := Icc a b)]
  exact hder.derivWithin ((uniqueDiffOn_Icc hab) x hx)

/-- Graph node H4-AREA, wcc.tex L.593–601: the finite-interval weighted H4
integrals are finite once the actual fourth jet is L2 and the datum
is C3. The exact radial weight (1+r^2)^j r is used. -/
theorem h4Area_weighted_H4_integrable {R : ℝ} {f : ℝ → ℝ}
    (hR : 0 < R) (hf : ContDiffOn ℝ 3 f (Icc 0 R))
    (h4 : MemLp (iteratedDerivWithin 4 f (Icc 0 R)) 2 (volume.restrict (Icc 0 R))) :
    ∀ j : ℕ, j ≤ 4 → IntegrableOn
      (fun r => (1+r^2)^j*(iteratedDerivWithin j f (Icc 0 R) r)^2*r) (Icc 0 R) := by
  intro j hj
  have hs : IntegrableOn (fun r => (iteratedDerivWithin j f (Icc 0 R) r)^2) (Icc 0 R) := by
    by_cases he : j=4
    · subst j
      exact h4.integrable_sq
    · exact ((hf.continuousOn_iteratedDerivWithin (by exact_mod_cast (show j ≤ 3 by omega))
        (uniqueDiffOn_Icc hR)).pow 2).integrableOn_compact isCompact_Icc
  have hw : ContinuousOn (fun r : ℝ => (1+r^2)^j*r) (Icc 0 R) := by fun_prop
  apply (hs.mul_continuousOn hw isCompact_Icc).congr_fun _ measurableSet_Icc
  intro r _
  dsimp only
  ring
end

-- Adapted from Upg277/FourthWeakSource.lean.
section
open Upg277
open Set MeasureTheory intervalIntegral CextO
open scoped ENNReal

/-- Graph nodes H4-GLUE#ac-pasting and H4-AREA, actual cone weak
fourth jet: the matched C3 physical cone and
its one-sided fourth bound yield AC and the weak-derivative identity
on the whole cone. For n=4 the fourth jet lies in every Lp with
0<p<23/9; for n>=5 it lies in L-infinity. Source matching and one-sided
bounds are retained as predecessor inputs, with no measurability premise. -/
theorem h4Glue_cone_weak_Lp_of_fourth_inputs {n : ℕ} {V0 ε : ℝ} {φbg : ℝ × ℝ → ℝ}
    (hε : 0 < ε) (hV0 : 0 < V0)
    (hφ : ContDiffOn ℝ 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
    (hd : ∀ t ∈ forwardConeInterval n V0 ε, t ≠ 0 →
      HasDerivWithinAt
        (iteratedDerivWithin 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
        (iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) t)
        (forwardConeInterval n V0 ε) t)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ forwardConeInterval n V0 ε, t ≠ 0 →
      |iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) t| ≤
        C*(1+|t|^(forwardHolderExponent n-1))) :
    let a := -|Elem.uEps ε|^(1/(2*(n:ℝ)))
    let I := forwardConeInterval n V0 ε
    let g := iteratedDerivWithin 3 (fun V => φbg (Elem.uEps ε,V)) I
    let g' := iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) I
    AbsolutelyContinuousOnInterval g a V0 ∧
    (∀ ψ : ℝ → ℝ, ContDiffOn ℝ 1 ψ I → ψ a=0 → ψ V0=0 →
      (∫ x in a..V0, g x*derivWithin ψ I x) = -(∫ x in a..V0, g' x*ψ x)) ∧
    (n=4 → ∀ p : ℝ, 0 < p → p < 23/9 → MemLp g' (ENNReal.ofReal p) (volume.restrict I)) ∧
    (n≠4 → MemLp g' ⊤ (volume.restrict I)) := by
  dsimp only
  let a := -|Elem.uEps ε|^(1/(2*(n:ℝ)))
  let I := forwardConeInterval n V0 ε
  let g := iteratedDerivWithin 3 (fun V => φbg (Elem.uEps ε,V)) I
  let g' := iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) I
  have ha : a < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr (Elem.uEps_neg hε).ne) _)
  have hg : ContinuousOn g (Icc a V0) :=
    hφ.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc (ha.trans hV0))
  have hd' : ∀ x ∈ Ioo a V0, x ≠ 0 → HasDerivAt g (g' x) x := by
    intro x hx hx0
    exact (hd x ⟨hx.1.le,hx.2.le⟩ hx0).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  obtain ⟨C,hC,hb⟩ := hbound
  by_cases hn : n=4
  · have he : forwardHolderExponent n-1 = -(9/23:ℝ) := by simp [forwardHolderExponent,hn]; norm_num
    have hmajor : ∀ x ∈ Icc a V0, x ≠ 0 → |g' x| ≤ C*(1+|x|^(-(9/23:ℝ))) := by
      intro x hx hx0
      simpa only [he] using hb x hx hx0
    obtain ⟨hac,hweak,hLp⟩ := h4Glue_acPasting_n4 ha hV0 hC hg hd' hmajor
    exact ⟨hac,hweak,fun _ => hLp,fun hne => False.elim (hne hn)⟩
  · have he : forwardHolderExponent n-1=0 := by simp [forwardHolderExponent,hn]
    have hmajor : ∀ x ∈ Icc a V0, x ≠ 0 → |g' x| ≤ 2*C := by
      intro x hx hx0
      have hh := hb x hx hx0
      rw [he,Real.rpow_zero] at hh
      linarith
    obtain ⟨hac,hweak,hLp⟩ := h4Glue_acPasting_bounded ha hV0 (by positivity) hg hd' hmajor
    exact ⟨hac,hweak,fun heq => False.elim (hn heq),fun _ => hLp⟩
end

-- Adapted from Upg277/ForwardAreaSobolev.lean.
section
open Upg277
open Set MeasureTheory CextO DoubleNull
open scoped ENNReal

/-- Graph nodes H4-AREA and C3-D1, and wcc.tex L.593–601:
the actual area-radius datum has an AC third jet, all four weighted
Sobolev integrals, and the sharp finite Lp range for its fourth jet.
The physical radius chart and matched one-sided fourth estimates remain
explicit predecessor inputs; no area-coordinate or measurability premise
is added. Constants here may depend on fixed epsilon. -/
theorem h4Area_forwardDatum_sobolev_of_fourth_inputs {n : ℕ} {V0 ε : ℝ}
    {rbg φbg : ℝ × ℝ → ℝ} (hε : 0 < ε) (hV0 : 0 < V0)
    (hr : ContDiffOn ℝ 4 (fun V => rbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
    (hcentre : rbg (Elem.uEps ε,-|Elem.uEps ε|^(1/(2*(n:ℝ)))) = 0)
    (hderiv : ∀ V ∈ forwardConeInterval n V0 ε,
      0 < derivWithin (fun W => rbg (Elem.uEps ε,W)) (forwardConeInterval n V0 ε) V)
    (hφ : ContDiffOn ℝ 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
    (hd : ∀ t ∈ forwardConeInterval n V0 ε, t ≠ 0 →
      HasDerivWithinAt
        (iteratedDerivWithin 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
        (iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) t)
        (forwardConeInterval n V0 ε) t)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ forwardConeInterval n V0 ε, t ≠ 0 →
      |iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) t| ≤
        C*(1+|t|^(forwardHolderExponent n-1))) :
    let J := Icc 0 (forwardRadius rbg V0 ε)
    let f := forwardDatum n rbg φbg V0 ε
    ContDiffOn ℝ 3 f J ∧
    AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 f J) 0 (forwardRadius rbg V0 ε) ∧
    (∀ j : ℕ, j ≤ 4 → IntegrableOn
      (fun r => (1+r^2)^j*(iteratedDerivWithin j f J r)^2*r) J) ∧
    (∀ p : ℝ, 0 < p → p < 23/9 → MemLp (iteratedDerivWithin 4 f J)
      (ENNReal.ofReal p) (volume.restrict J)) := by
  dsimp only
  let a := -|Elem.uEps ε|^(1/(2*(n:ℝ)))
  let I := forwardConeInterval n V0 ε
  let J := Icc 0 (forwardRadius rbg V0 ε)
  let f := fun V => φbg (Elem.uEps ε,V)
  let g := forwardAreaInverse n rbg V0 ε
  have hab : a < V0 := Mga268.mgApp_cone_endpoints hε hV0
  have hR := Mga268.mgApp_forwardRadius_pos hε hV0 hr.continuousOn hcentre hderiv
  have himage := Mga268.mgApp_radius_image hε hV0 hr.continuousOn hcentre hderiv
  have hnt : I.Nontrivial := ⟨a,⟨le_rfl,hab.le⟩,V0,⟨hab.le,le_rfl⟩,hab.ne⟩
  let : IsFiniteMeasure (volume.restrict I) := by
    dsimp only [I,forwardConeInterval]
    infer_instance
  have hD : IsIncrDiffeoOn 4 (fun V => rbg (Elem.uEps ε,V)) g I J := by
    change IsIncrDiffeoOn 4 (fun V => rbg (Elem.uEps ε,V))
      (Function.invFunOn (fun V => rbg (Elem.uEps ε,V)) I) I
      (Icc 0 (forwardRadius rbg V0 ε))
    rw [← himage]
    exact Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos
      ordConnected_Icc hnt hr (by norm_num) hderiv
  have hpG : ∀ x ∈ J, 0 < derivWithin g J x := fun x hx => hD.symm.derivWithin_pos (by norm_num) hx
  have hw := h4Glue_cone_weak_Lp_of_fourth_inputs hε hV0 hφ hd hbound
  have hsourceLp (p : ℝ) (hp : 0 < p) (hpmax : p < 23/9) :
      MemLp (iteratedDerivWithin 4 f I) (ENNReal.ofReal p) (volume.restrict I) := by
    by_cases hn : n=4
    · exact hw.2.2.1 hn p hp hpmax
    · exact (hw.2.2.2 hn).mono_exponent le_top
  have hL1 : IntegrableOn (iteratedDerivWithin 4 f I) I := by
    have hh := hsourceLp 1 (by norm_num) (by norm_num)
    rw [ENNReal.ofReal_one,memLp_one_iff_integrable] at hh
    exact hh
  have htrans (p : ℝ) (hp : 0 < p) (hpmax : p < 23/9) :=
    h4Area_sobolev_comp hR hab hp hφ hD.contDiffOn_inv hD.mapsTo_inv hpG hw.1 hd hL1 (hsourceLp p hp hpmax)
  have hjets (j : ℕ) : iteratedDerivWithin j (forwardDatum n rbg φbg V0 ε) J =
      fun x => (1-ε)*iteratedDerivWithin j (f ∘ g) J x := by
    funext x
    exact iteratedDerivWithin_const_mul_field (1-ε) (f ∘ g)
  have hc := (htrans 2 (by norm_num) (by norm_num)).1
  have hac := (htrans 2 (by norm_num) (by norm_num)).2.1
  have hdatum : ContDiffOn ℝ 3 (forwardDatum n rbg φbg V0 ε) J := contDiffOn_const.mul hc
  have hLp (p : ℝ) (hp : 0 < p) (hpmax : p < 23/9) :
      MemLp (iteratedDerivWithin 4 (forwardDatum n rbg φbg V0 ε) J)
        (ENNReal.ofReal p) (volume.restrict J) := by
    rw [hjets 4]
    exact ((htrans p hp hpmax).2.2).const_mul (1-ε)
  refine ⟨hdatum,?_,?_,hLp⟩
  · rw [hjets 3]
    exact hac.const_mul (1-ε)
  · apply h4Area_weighted_H4_integrable hR hdatum
    have hh := hLp 2 (by norm_num) (by norm_num)
    simpa only [ENNReal.ofReal_ofNat] using hh
end

-- Adapted from Upg277/AreaJetL2.lean.
section
open Upg277
open Set MeasureTheory

/-- Graph node H4-AREA: all jets through
order four are L2 for Lebesgue measure dr; C3 supplies the lower jets,
and the fourth jet is the single noncontinuous input. -/
theorem h4Area_all_jets_L2 {a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContDiffOn ℝ 3 f (Icc a b))
    (h4 : MemLp (iteratedDerivWithin 4 f (Icc a b)) 2 (volume.restrict (Icc a b))) :
    ∀ j : ℕ, j ≤ 4 → MemLp (iteratedDerivWithin j f (Icc a b)) 2
      (volume.restrict (Icc a b)) := by
  intro j hj
  by_cases he : j=4
  · simpa only [he] using h4
  · exact h4Area_memLp_of_continuousOn (hf.continuousOn_iteratedDerivWithin
      (by exact_mod_cast (show j ≤ 3 by omega)) (uniqueDiffOn_Icc hab))
end

-- Adapted from Upg277/AreaWeakJets.lean.
section
open Upg277
open Set MeasureTheory intervalIntegral

/-- Graph node H4-AREA,: an AC within-domain jet has
its next within-derivative as weak derivative on the interval. Compactly
supported tests are represented by C1 tests vanishing at both endpoints. -/
theorem h4Area_weak_jet_of_ac {a b : ℝ} {f : ℝ → ℝ} {j : ℕ}
    (hab : a ≤ b)
    (hac : AbsolutelyContinuousOnInterval (iteratedDerivWithin j f (Icc a b)) a b) :
    ∀ ψ : ℝ → ℝ, ContDiffOn ℝ 1 ψ (Icc a b) → ψ a=0 → ψ b=0 →
      (∫ x in a..b, iteratedDerivWithin j f (Icc a b) x*derivWithin ψ (Icc a b) x) =
        -(∫ x in a..b, iteratedDerivWithin (j+1) f (Icc a b) x*ψ x) := by
  intro ψ hψ hψa hψb
  have hψac : AbsolutelyContinuousOnInterval ψ a b :=
    (show ContDiffOn ℝ 1 ψ (uIcc a b) by rwa [uIcc_of_le hab]).absolutelyContinuousOnInterval
  have hparts := hac.integral_mul_deriv_eq_deriv_mul hψac
  have hleft : (∫ x in a..b, iteratedDerivWithin j f (Icc a b) x*derivWithin ψ (Icc a b) x) =
      ∫ x in a..b, iteratedDerivWithin j f (Icc a b) x*deriv ψ x := by
    apply integral_congr_uIoo
    intro x hx
    rw [uIoo_of_le hab] at hx
    change iteratedDerivWithin j f (Icc a b) x*derivWithin ψ (Icc a b) x =
      iteratedDerivWithin j f (Icc a b) x*deriv ψ x
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
  have hright : (∫ x in a..b, deriv (iteratedDerivWithin j f (Icc a b)) x*ψ x) =
      ∫ x in a..b, iteratedDerivWithin (j+1) f (Icc a b) x*ψ x := by
    apply integral_congr_uIoo
    intro x hx
    rw [uIoo_of_le hab] at hx
    change deriv (iteratedDerivWithin j f (Icc a b)) x*ψ x =
      iteratedDerivWithin (j+1) f (Icc a b) x*ψ x
    rw [iteratedDerivWithin_succ,derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
  rw [hleft,← hright]
  simpa only [hψa,hψb,mul_zero,sub_zero,zero_sub] using hparts

/-- Graph node H4-AREA, all weak derivative identities through order four follow
from within-domain C3 and absolute continuity of the third jet. -/
theorem h4Area_weak_H4_of_ac {a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContDiffOn ℝ 3 f (Icc a b))
    (hac : AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 f (Icc a b)) a b) :
    ∀ j : ℕ, j < 4 → ∀ ψ : ℝ → ℝ, ContDiffOn ℝ 1 ψ (Icc a b) → ψ a=0 → ψ b=0 →
      (∫ x in a..b, iteratedDerivWithin j f (Icc a b) x*derivWithin ψ (Icc a b) x) =
        -(∫ x in a..b, iteratedDerivWithin (j+1) f (Icc a b) x*ψ x) := by
  intro j hj
  apply h4Area_weak_jet_of_ac hab.le
  by_cases he : j=3
  · simpa only [he] using hac
  · have hc : ContDiffOn ℝ 1 (iteratedDerivWithin j f (Icc a b)) (Icc a b) :=
      ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin (uniqueDiffOn_Icc hab)).mp
        (hf.of_le (by exact_mod_cast (show j+1 ≤ 3 by omega)))).2
    exact (show ContDiffOn ℝ 1 (iteratedDerivWithin j f (Icc a b)) (uIcc a b) by
      simpa only [uIcc_of_le hab.le] using hc).absolutelyContinuousOnInterval
end

-- Adapted from Upg277/ForwardAreaRegularity.lean.
section
open Upg277
open Set MeasureTheory CextO intervalIntegral
open scoped ENNReal

/-- Graph nodes H4-AREA and C3-D1 (wcc.tex L.593–601): the actual forward area datum satisfies the direct
H4 and Holder conclusions. Its four distributional derivative identities,
Lebesgue L2 jets, radial weighted integrals, AC third jet and sharp finite
Lp fourth range are all explicit. The source physical predecessors remain
inputs under this conditional name, with no stronger regularity premise. -/
theorem h4Area_forwardDatum_regularity_of_fourth_inputs {n : ℕ} {V0 ε : ℝ}
    {rbg φbg : ℝ × ℝ → ℝ} (hε : 0 < ε) (hV0 : 0 < V0)
    (hr : ContDiffOn ℝ 4 (fun V => rbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
    (hcentre : rbg (Elem.uEps ε,-|Elem.uEps ε|^(1/(2*(n:ℝ)))) = 0)
    (hderiv : ∀ V ∈ forwardConeInterval n V0 ε,
      0 < derivWithin (fun W => rbg (Elem.uEps ε,W)) (forwardConeInterval n V0 ε) V)
    (hφ : ContDiffOn ℝ 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
    (hd : ∀ t ∈ forwardConeInterval n V0 ε, t ≠ 0 →
      HasDerivWithinAt
        (iteratedDerivWithin 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
        (iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) t)
        (forwardConeInterval n V0 ε) t)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ forwardConeInterval n V0 ε, t ≠ 0 →
      |iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) t| ≤
        C*(1+|t|^(forwardHolderExponent n-1))) :
    let J := Icc 0 (forwardRadius rbg V0 ε)
    let f := forwardDatum n rbg φbg V0 ε
    ContDiffOn ℝ 3 f J ∧
    (∃ K : ℝ, ∀ x ∈ J, ∀ y ∈ J,
      |iteratedDerivWithin 3 f J x-iteratedDerivWithin 3 f J y| ≤ K*|x-y|^forwardHolderExponent n) ∧
    AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 f J) 0 (forwardRadius rbg V0 ε) ∧
    (∀ j : ℕ, j ≤ 4 → MemLp (iteratedDerivWithin j f J) 2 (volume.restrict J)) ∧
    (∀ j : ℕ, j < 4 → ∀ ψ : ℝ → ℝ, ContDiffOn ℝ 1 ψ J → ψ 0=0 → ψ (forwardRadius rbg V0 ε)=0 →
      (∫ x in 0..forwardRadius rbg V0 ε, iteratedDerivWithin j f J x*derivWithin ψ J x) =
        -(∫ x in 0..forwardRadius rbg V0 ε, iteratedDerivWithin (j+1) f J x*ψ x)) ∧
    (∀ j : ℕ, j ≤ 4 → IntegrableOn (fun r => (1+r^2)^j*(iteratedDerivWithin j f J r)^2*r) J) ∧
    (∀ p : ℝ, 0 < p → p < 23/9 → MemLp (iteratedDerivWithin 4 f J)
      (ENNReal.ofReal p) (volume.restrict J)) := by
  dsimp only
  obtain ⟨hf,hac,hw,hp⟩ := h4Area_forwardDatum_sobolev_of_fourth_inputs hε hV0 hr hcentre hderiv hφ hd hbound
  have hH := (h4Area_forwardDatum_of_fourth_inputs hε hV0 hr hcentre hderiv hφ hd hbound).2
  have hR := Mga268.mgApp_forwardRadius_pos hε hV0 hr.continuousOn hcentre hderiv
  have h4 : MemLp (iteratedDerivWithin 4 (forwardDatum n rbg φbg V0 ε)
      (Icc 0 (forwardRadius rbg V0 ε))) 2 (volume.restrict (Icc 0 (forwardRadius rbg V0 ε))) := by
    simpa only [ENNReal.ofReal_ofNat] using hp 2 (by norm_num) (by norm_num)
  exact ⟨hf,hH,hac,h4Area_all_jets_L2 hR hf h4,h4Area_weak_H4_of_ac hR hf hac,hw,hp⟩
end

-- Adapted from Upg277/ForwardAreaFull.lean.
section
open Upg277
open Set MeasureTheory CextO intervalIntegral
open scoped ENNReal

/-- Graph node H4-AREA, all source regularity clauses
(44–49,259–273; wcc.tex L.593–601): the physical
one-sided estimates, matched C3 cone and positive C4 radius chart give
the complete area-radius Sobolev/Holder statement, smoothness including
the centre, and the source n=4 pointwise bound. The physical predecessor
outputs remain explicit under this conditional name. -/
theorem h4Area_forwardDatum_full_of_physical_inputs {n : ℕ} {V0 ε : ℝ}
    {rbg φbg : ℝ × ℝ → ℝ} (hε : 0 < ε) (hV0 : 0 < V0)
    (hr : ContDiffOn ℝ 4 (fun V => rbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
    (hcentre : rbg (Elem.uEps ε,-|Elem.uEps ε|^(1/(2*(n:ℝ)))) = 0)
    (hderiv : ∀ V ∈ forwardConeInterval n V0 ε,
      0 < derivWithin (fun W => rbg (Elem.uEps ε,W)) (forwardConeInterval n V0 ε) V)
    (hφ : ContDiffOn ℝ 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
    (hd : ∀ t ∈ forwardConeInterval n V0 ε, t ≠ 0 →
      HasDerivWithinAt
        (iteratedDerivWithin 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
        (iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) t)
        (forwardConeInterval n V0 ε) t)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ forwardConeInterval n V0 ε, t ≠ 0 →
      |iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) t| ≤
        C*(1+|t|^(forwardHolderExponent n-1)))
    (hrs : ContDiffOn ℝ (⊤ : ℕ∞) (fun V => rbg (Elem.uEps ε,V))
      (Ico (-|Elem.uEps ε|^(1/(2*(n:ℝ)))) 0))
    (hφs : ContDiffOn ℝ (⊤ : ℕ∞) (fun V => φbg (Elem.uEps ε,V))
      (Ico (-|Elem.uEps ε|^(1/(2*(n:ℝ)))) 0)) :
    let J := Icc 0 (forwardRadius rbg V0 ε)
    let f := forwardDatum n rbg φbg V0 ε
    ContDiffOn ℝ 3 f J ∧
    (∃ K : ℝ, ∀ x ∈ J, ∀ y ∈ J,
      |iteratedDerivWithin 3 f J x-iteratedDerivWithin 3 f J y| ≤ K*|x-y|^forwardHolderExponent n) ∧
    AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 f J) 0 (forwardRadius rbg V0 ε) ∧
    (∀ j : ℕ, j ≤ 4 → MemLp (iteratedDerivWithin j f J) 2 (volume.restrict J)) ∧
    (∀ j : ℕ, j < 4 → ∀ ψ : ℝ → ℝ, ContDiffOn ℝ 1 ψ J → ψ 0=0 → ψ (forwardRadius rbg V0 ε)=0 →
      (∫ x in 0..forwardRadius rbg V0 ε, iteratedDerivWithin j f J x*derivWithin ψ J x) =
        -(∫ x in 0..forwardRadius rbg V0 ε, iteratedDerivWithin (j+1) f J x*ψ x)) ∧
    (∀ j : ℕ, j ≤ 4 → IntegrableOn (fun r => (1+r^2)^j*(iteratedDerivWithin j f J r)^2*r) J) ∧
    (∀ p : ℝ, 0 < p → p < 23/9 → MemLp (iteratedDerivWithin 4 f J)
      (ENNReal.ofReal p) (volume.restrict J)) ∧
    (n=4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ V ∈ forwardConeInterval n V0 ε,
      |iteratedDerivWithin 4 (fun W => φbg (Elem.uEps ε,W)) (forwardConeInterval n V0 ε) V| ≤
        C*(1+|V|^(-(9/23:ℝ)))) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) f (Ico 0 (rbg (Elem.uEps ε,0))) := by
  dsimp only
  have hreg := h4Area_forwardDatum_regularity_of_fourth_inputs hε hV0 hr hcentre hderiv hφ hd hbound
  have hs := h4Area_forwardDatum_smooth_of_interior_inputs hε hV0 (hr.of_le (by norm_num)) hcentre hderiv hrs hφs
  refine ⟨hreg.1,hreg.2.1,hreg.2.2.1,hreg.2.2.2.1,hreg.2.2.2.2.1,hreg.2.2.2.2.2.1,
    hreg.2.2.2.2.2.2,?_,hs⟩
  intro hn
  obtain ⟨C,hC,hbound⟩ := hbound
  let F := iteratedDerivWithin 4 (fun W => φbg (Elem.uEps ε,W)) (forwardConeInterval n V0 ε)
  let B := C+|F 0|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B,hB,?_⟩
  intro V hV
  by_cases hV0 : V=0
  · subst V
    have hh : |F 0| ≤ B := by dsimp [B]; linarith only [hC]
    calc |F 0| ≤ B := hh
         _ ≤ B*(1+|(0:ℝ)|^(-(9/23:ℝ))) := by
           simpa only [mul_one] using mul_le_mul_of_nonneg_left
             (show 1 ≤ 1+|(0:ℝ)|^(-(9/23:ℝ)) from le_add_of_nonneg_right (by positivity)) hB
  · have hh := hbound V hV hV0
    have he : forwardHolderExponent n-1=-(9/23:ℝ) := by
      simp only [forwardHolderExponent,hn,ite_true]
      norm_num
    rw [he] at hh
    have hCB : C ≤ B := by dsimp [B]; linarith only [abs_nonneg (F 0)]
    exact hh.trans (mul_le_mul_of_nonneg_right hCB (by positivity))
end

-- Adapted from H4Glue/CompactInterior.lean.
section
open Upg277
open Set CextO

/-- Graph nodes H4-AREA and H4-GLUE (H4-CHECK L44–49, L271):
compact interior smoothness supplies the missing finite bound between
the centre and the matching curve. Thus a Region II singular bound near
zero extends to the whole negative cone, with an epsilon-dependent
constant chosen before the coordinate. -/
theorem h4Area_compactInterior_bound {n : ℕ} {a c : ℝ} {g4 : ℝ → ℝ}
    (_hac : a ≤ c) (hc : c < 0)
    (hRIISM : ContinuousOn g4 (Ico a 0))
    (hH4RII : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ico c 0,
      |g4 x| ≤ C*(1+|x|^(forwardHolderExponent n-1))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ico a 0,
      |g4 x| ≤ C*(1+|x|^(forwardHolderExponent n-1)) := by
  obtain ⟨C,hC,hbound⟩ := hH4RII
  have hsub : Icc a c ⊆ Ico a 0 := fun _ hx => ⟨hx.1,hx.2.trans_lt hc⟩
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hRIISM.mono hsub)
  let K := max B 0+C
  have hK : 0 ≤ K := add_nonneg (le_max_right _ _) hC
  have hCK : C ≤ K := le_add_of_nonneg_left (le_max_right B 0)
  refine ⟨K,hK,?_⟩
  intro x hx
  by_cases hxc : c ≤ x
  · exact (hbound x ⟨hxc,hx.2⟩).trans (mul_le_mul_of_nonneg_right hCK (by positivity))
  · have hxbound : |g4 x| ≤ K := by
      have hh := hB x ⟨hx.1,(not_le.mp hxc).le⟩
      rw [Real.norm_eq_abs] at hh
      exact hh.trans ((le_max_left B 0).trans (le_add_of_nonneg_right hC))
    exact hxbound.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (show 1 ≤ 1+|x|^(forwardHolderExponent n-1) from
          le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)) hK)


open Set Filter Topology

/-- Graph node H4-AREA#interior-smooth (H4-CHECK L44–49, L271):
the fourth jet taken in the full closed cone is continuous on its smooth
negative portion. The within-domain derivatives agree locally at the
centre endpoint as well as at interior points. -/
theorem h4Area_fourth_continuous_interior {a b : ℝ} {φ : ℝ → ℝ}
    (_ha : a < 0) (hb : 0 ≤ b)
    (hRIISM : ContDiffOn ℝ (⊤ : ℕ∞) φ (Ico a 0)) :
    ContinuousOn (iteratedDerivWithin 4 φ (Icc a b)) (Ico a 0) := by
  have heq : EqOn (iteratedDerivWithin 4 φ (Icc a b))
      (iteratedDerivWithin 4 φ (Ico a 0)) (Ico a 0) := by
    intro x hx
    have hset : Icc a b =ᶠ[𝓝 x] Ico a 0 := by
      filter_upwards [Iio_mem_nhds hx.2] with y hy
      apply propext
      exact ⟨fun h => ⟨h.1,hy⟩,fun h => ⟨h.1,hy.le.trans hb⟩⟩
    exact congrArg (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => ℝ) ℝ => A (fun _ => 1))
      (iteratedFDerivWithin_congr_set (𝕜 := ℝ) (f := φ) hset 4)
  have hc := hRIISM.continuousOn_iteratedDerivWithin (m := 4) (by simp)
    (uniqueDiffOn_Ico a 0)
  exact hc.congr (fun x hx => heq hx)
end

-- Adapted from H4Glue/Area.lean.
section
open Upg277
open Set MeasureTheory CextO Upg277 intervalIntegral
open scoped ENNReal

/-- Graph node H4-AREA (H4-CHECK L31–35,44–49,259–273): all source
area-radius regularity clauses from the separate Region II and exterior
predecessor estimates. Compact interior smoothness supplies the centre
portion; the Region II estimate is only assumed from the curve onwards.
No global fourth-bound or area regularity premise is inserted. -/
theorem h4Area_of_inputs {n : ℕ} {V0 ε : ℝ}
    {rbg φbg : ℝ × ℝ → ℝ} (hε : 0 < ε) (hV0 : 0 < V0)
    (hr : ContDiffOn ℝ 4 (fun V => rbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
    (hcentre : rbg (Elem.uEps ε,-|Elem.uEps ε|^(1/(2*(n:ℝ)))) = 0)
    (hderiv : ∀ V ∈ forwardConeInterval n V0 ε,
      0 < derivWithin (fun W => rbg (Elem.uEps ε,W)) (forwardConeInterval n V0 ε) V)
    (hφ : ContDiffOn ℝ 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
    (hd : ∀ t ∈ forwardConeInterval n V0 ε, t ≠ 0 →
      HasDerivWithinAt
        (iteratedDerivWithin 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
        (iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) t)
        (forwardConeInterval n V0 ε) t)
    (c : ℝ) (hc : c < 0) (hac : (-|Elem.uEps ε|^(1/(2*(n:ℝ)))) ≤ c)
    (hH4RII : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico c 0,
      |iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) t| ≤ C*(1+|t|^(forwardHolderExponent n-1)))
    (hH4EXT : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 V0, |iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) t| ≤ C)
    (hrs : ContDiffOn ℝ (⊤ : ℕ∞) (fun V => rbg (Elem.uEps ε,V))
      (Ico (-|Elem.uEps ε|^(1/(2*(n:ℝ)))) 0))
    (hφs : ContDiffOn ℝ (⊤ : ℕ∞) (fun V => φbg (Elem.uEps ε,V))
      (Ico (-|Elem.uEps ε|^(1/(2*(n:ℝ)))) 0)) :
    let J := Icc 0 (forwardRadius rbg V0 ε)
    let f := forwardDatum n rbg φbg V0 ε
    ContDiffOn ℝ 3 f J ∧
    (∃ K : ℝ, ∀ x ∈ J, ∀ y ∈ J,
      |iteratedDerivWithin 3 f J x-iteratedDerivWithin 3 f J y| ≤ K*|x-y|^forwardHolderExponent n) ∧
    AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 f J) 0 (forwardRadius rbg V0 ε) ∧
    (∀ j : ℕ, j ≤ 4 → MemLp (iteratedDerivWithin j f J) 2 (volume.restrict J)) ∧
    (∀ j : ℕ, j < 4 → ∀ ψ : ℝ → ℝ, ContDiffOn ℝ 1 ψ J → ψ 0=0 → ψ (forwardRadius rbg V0 ε)=0 →
      (∫ x in 0..forwardRadius rbg V0 ε, iteratedDerivWithin j f J x*derivWithin ψ J x) =
        -(∫ x in 0..forwardRadius rbg V0 ε, iteratedDerivWithin (j+1) f J x*ψ x)) ∧
    (∀ j : ℕ, j ≤ 4 → IntegrableOn (fun r => (1+r^2)^j*(iteratedDerivWithin j f J r)^2*r) J) ∧
    (∀ p : ℝ, 0 < p → p < 23/9 → MemLp (iteratedDerivWithin 4 f J)
      (ENNReal.ofReal p) (volume.restrict J)) ∧
    (n=4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ V ∈ forwardConeInterval n V0 ε,
      |iteratedDerivWithin 4 (fun W => φbg (Elem.uEps ε,W)) (forwardConeInterval n V0 ε) V| ≤
        C*(1+|V|^(-(9/23:ℝ)))) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) f (Ico 0 (rbg (Elem.uEps ε,0))) := by
  have ha : (-|Elem.uEps ε|^(1/(2*(n:ℝ)))) < 0 :=
    neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr (Elem.uEps_neg hε).ne) _)
  have hnegative := h4Area_fourth_continuous_interior ha hV0.le hφs
  obtain ⟨Cm,hCm,hm⟩ := h4Area_compactInterior_bound hac hc hnegative hH4RII
  obtain ⟨Cp,hCp,hp⟩ := hH4EXT
  have hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ forwardConeInterval n V0 ε, t ≠ 0 →
      |iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) t| ≤ C*(1+|t|^(forwardHolderExponent n-1)) := by
    refine ⟨Cm+Cp,add_nonneg hCm hCp,?_⟩
    intro t ht ht0
    by_cases htneg : t < 0
    · exact (hm t ⟨ht.1,htneg⟩).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCp) (by positivity))
    · have htpos : 0 < t := lt_of_le_of_ne (le_of_not_gt htneg) (Ne.symm ht0)
      calc |iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) t| ≤ Cp := hp t ⟨htpos,ht.2⟩
        _ ≤ Cm+Cp := le_add_of_nonneg_left hCm
        _ ≤ (Cm+Cp)*(1+|t|^(forwardHolderExponent n-1)) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left
            (show (1:ℝ) ≤ 1+|t|^(forwardHolderExponent n-1) from
              le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg t) _)) (add_nonneg hCm hCp)
  exact h4Area_forwardDatum_full_of_physical_inputs hε hV0 hr hcentre hderiv hφ hd hbound hrs hφs
end

-- Adapted from H4Glue/ConeDerivative.lean.
section
open Upg277
open Set Filter Topology

/-- Graph nodes H4-GLUE and H4-AREA (H4-CHECK L253–273): away
from zero the third full-cone jet has the fourth full-cone jet as its
within-domain derivative. The source one-sided C4 regularity suffices;
no compatibility premise for derivatives on the full cone is required. -/
theorem h4Glue_fourth_derivative {a b : ℝ} {f : ℝ → ℝ}
    (ha : a < 0) (hb : 0 < b)
    (hneg : ContDiffOn ℝ 4 f (Ico a 0))
    (hpos : ContDiffOn ℝ 4 f (Icc 0 b)) :
    ∀ x ∈ Icc a b, x ≠ 0 →
      HasDerivWithinAt (iteratedDerivWithin 3 f (Icc a b))
        (iteratedDerivWithin 4 f (Icc a b) x) (Icc a b) x := by
  intro x hx hx0
  have hJ : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc (ha.trans hb)
  have hf4 : ContDiffWithinAt ℝ 4 f (Icc a b) x := by
    by_cases hxneg : x < 0
    · apply (hneg x ⟨hx.1,hxneg⟩).congr_set
      filter_upwards [Iio_mem_nhds hxneg] with y hy
      apply propext
      exact ⟨fun h => ⟨h.1,hy.le.trans hb.le⟩,fun h => ⟨h.1,hy⟩⟩
    · have hxpos : 0 < x := lt_of_le_of_ne (le_of_not_gt hxneg) (Ne.symm hx0)
      apply (hpos x ⟨hxpos.le,hx.2⟩).congr_set
      filter_upwards [Ioi_mem_nhds hxpos] with y hy
      apply propext
      exact ⟨fun h => ⟨ha.le.trans h.1,h.2⟩,fun h => ⟨hy.le,h.2⟩⟩
  have hd := hf4.differentiableWithinAt_iteratedDerivWithin
    (by norm_num : (3:WithTop ℕ∞) < 4) (by simpa only [insert_eq_of_mem hx] using hJ)
  simpa only [iteratedDerivWithin_succ] using hd.hasDerivWithinAt
end

-- Adapted from H4Glue/AreaFromTraces.lean.
section
open Upg277
open Set MeasureTheory CextO Upg277 intervalIntegral Filter Topology
open scoped ENNReal

/-- Graph node H4-AREA (H4-CHECK L31–35,44–49,259–273): all
area-radius conclusions from the actual one-sided scalar trace outputs.
The fourth-jet derivative relation is derived from interior smoothness
and recovered exterior C4. Region II jets are accepted on their own
closed interval and transferred by locality; compactness fills the
centre portion. No derivative-compatibility input is added. -/
theorem h4Area_of_trace_inputs {n : ℕ} {V0 ε : ℝ}
    {rbg φbg : ℝ × ℝ → ℝ} (hε : 0 < ε) (hV0 : 0 < V0)
    (hr : ContDiffOn ℝ 4 (fun V => rbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
    (hcentre : rbg (Elem.uEps ε,-|Elem.uEps ε|^(1/(2*(n:ℝ)))) = 0)
    (hderiv : ∀ V ∈ forwardConeInterval n V0 ε,
      0 < derivWithin (fun W => rbg (Elem.uEps ε,W)) (forwardConeInterval n V0 ε) V)
    (hφ : ContDiffOn ℝ 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
    (hH4EXT_regular : ContDiffOn ℝ 4 (fun V => φbg (Elem.uEps ε,V)) (Icc 0 V0))
    (c : ℝ) (hc : c < 0) (hac : (-|Elem.uEps ε|^(1/(2*(n:ℝ)))) ≤ c)
    (hH4RII : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico c 0,
      |iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) (Icc c 0) t| ≤ C*(1+|t|^(forwardHolderExponent n-1)))
    (hH4EXT : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 V0, |iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) (Icc 0 V0) t| ≤ C)
    (hrs : ContDiffOn ℝ (⊤ : ℕ∞) (fun V => rbg (Elem.uEps ε,V))
      (Ico (-|Elem.uEps ε|^(1/(2*(n:ℝ)))) 0))
    (hφs : ContDiffOn ℝ (⊤ : ℕ∞) (fun V => φbg (Elem.uEps ε,V))
      (Ico (-|Elem.uEps ε|^(1/(2*(n:ℝ)))) 0)) :
    let J := Icc 0 (forwardRadius rbg V0 ε)
    let f := forwardDatum n rbg φbg V0 ε
    ContDiffOn ℝ 3 f J ∧
    (∃ K : ℝ, ∀ x ∈ J, ∀ y ∈ J,
      |iteratedDerivWithin 3 f J x-iteratedDerivWithin 3 f J y| ≤ K*|x-y|^forwardHolderExponent n) ∧
    AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 f J) 0 (forwardRadius rbg V0 ε) ∧
    (∀ j : ℕ, j ≤ 4 → MemLp (iteratedDerivWithin j f J) 2 (volume.restrict J)) ∧
    (∀ j : ℕ, j < 4 → ∀ ψ : ℝ → ℝ, ContDiffOn ℝ 1 ψ J → ψ 0=0 → ψ (forwardRadius rbg V0 ε)=0 →
      (∫ x in 0..forwardRadius rbg V0 ε, iteratedDerivWithin j f J x*derivWithin ψ J x) =
        -(∫ x in 0..forwardRadius rbg V0 ε, iteratedDerivWithin (j+1) f J x*ψ x)) ∧
    (∀ j : ℕ, j ≤ 4 → IntegrableOn (fun r => (1+r^2)^j*(iteratedDerivWithin j f J r)^2*r) J) ∧
    (∀ p : ℝ, 0 < p → p < 23/9 → MemLp (iteratedDerivWithin 4 f J)
      (ENNReal.ofReal p) (volume.restrict J)) ∧
    (n=4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ V ∈ forwardConeInterval n V0 ε,
      |iteratedDerivWithin 4 (fun W => φbg (Elem.uEps ε,W)) (forwardConeInterval n V0 ε) V| ≤
        C*(1+|V|^(-(9/23:ℝ)))) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) f (Ico 0 (rbg (Elem.uEps ε,0))) := by
  let a := -|Elem.uEps ε|^(1/(2*(n:ℝ)))
  let f := fun V => φbg (Elem.uEps ε,V)
  have ha : a < 0 :=
    neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr (Elem.uEps_neg hε).ne) _)
  have hd := h4Glue_fourth_derivative ha hV0 (hφs.of_le (by simp)) hH4EXT_regular
  have hjet {J K : Set ℝ} {x : ℝ} (he : J =ᶠ[𝓝 x] K) :
      iteratedDerivWithin 4 f J x = iteratedDerivWithin 4 f K x :=
    congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => ℝ) ℝ => M (fun _ => 1))
      (iteratedFDerivWithin_congr_set (𝕜 := ℝ) he 4)
  have hRII : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico (c/2) 0,
      |iteratedDerivWithin 4 f (forwardConeInterval n V0 ε) t| ≤
        C*(1+|t|^(forwardHolderExponent n-1)) := by
    obtain ⟨C,hC,h⟩ := hH4RII
    refine ⟨C,hC,?_⟩
    intro t ht
    have hct : c < t := by linarith only [hc,ht.1]
    have he : Icc c 0 =ᶠ[𝓝 t] forwardConeInterval n V0 ε := by
      filter_upwards [Ioo_mem_nhds hct ht.2] with y hy
      apply propext
      constructor
      · intro _
        exact ⟨hac.trans hy.1.le,hy.2.le.trans hV0.le⟩
      · intro _
        exact ⟨hy.1.le,hy.2.le⟩
    rw [← hjet he]
    exact h t ⟨hct.le,ht.2⟩
  have hEXT : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 V0,
      |iteratedDerivWithin 4 f (forwardConeInterval n V0 ε) t| ≤ C := by
    obtain ⟨C,hC,h⟩ := hH4EXT
    refine ⟨C,hC,?_⟩
    intro t ht
    have he : Icc 0 V0 =ᶠ[𝓝 t] forwardConeInterval n V0 ε := by
      filter_upwards [Ioi_mem_nhds ht.1] with y hy
      apply propext
      exact ⟨fun h => ⟨ha.le.trans h.1,h.2⟩,fun h => ⟨hy.le,h.2⟩⟩
    rw [← hjet he]
    exact h t ht
  exact h4Area_of_inputs hε hV0 hr hcentre hderiv hφ hd (c/2)
    (by linarith only [hc]) (by linarith only [hac,hc]) hRII hEXT hrs hφs
end

end CriticalCollapse.C3Fwd
