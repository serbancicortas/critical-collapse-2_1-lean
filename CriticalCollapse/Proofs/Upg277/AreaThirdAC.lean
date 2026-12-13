module

public import CriticalCollapse.Proofs.Upg277.AreaACTransport
public import CriticalCollapse.Proofs.Cxo269.HolderComposition

@[expose] public section
namespace CriticalCollapse.Upg277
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

end CriticalCollapse.Upg277
