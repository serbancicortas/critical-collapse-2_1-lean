module

public import CriticalCollapse.Proofs.Cext206.HolderOne
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

@[expose] public section
namespace CriticalCollapse.Cxo269
open Set ZClass Cext206
open scoped ENNReal

/-- Graph node H4-AREA, Holder conversion step:
a C3 scalar with Holder third derivative retains that exponent under
a C4 interval change of variables. The Holder constant is finite on the
fixed intervals; no uniformity in the coordinate map is claimed. -/
theorem h4Area_thirdHolder_comp {a b c d α : ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hcd : c < d) (hα : 0 ≤ α ∧ α ≤ 1)
    (hf : ContDiffOn ℝ 3 f (Icc c d))
    (hg : ContDiffOn ℝ 4 g (Icc a b))
    (hm : MapsTo g (Icc a b) (Icc c d))
    (hH : holderSemi1 α (Icc c d) (iteratedDerivWithin 3 f (Icc c d)) < ⊤) :
    ContDiffOn ℝ 3 (f ∘ g) (Icc a b) ∧
    holderSemi1 α (Icc a b) (iteratedDerivWithin 3 (f ∘ g) (Icc a b)) < ⊤ := by
  let I := Icc a b
  let J := Icc c d
  have hI := uniqueDiffOn_Icc hab
  have hJ := uniqueDiffOn_Icc hcd
  have hg1 : ContDiffOn ℝ 1 g I := hg.of_le (by norm_num)
  have hg3 : ContDiffOn ℝ 3 g I := hg.of_le (by norm_num)
  have hp : ContDiffOn ℝ 1 (derivWithin g I) I :=
    (hg.derivWithin hI (show (1:WithTop ℕ∞)+1 ≤ 4 by norm_num))
  have hg2 : ContDiffOn ℝ 1 (iteratedDerivWithin 2 g I) I :=
    ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hI).mp hg3).2
  have hgD3 : ContDiffOn ℝ 1 (iteratedDerivWithin 3 g I) I :=
    ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hI).mp hg).2
  have hf2 : ContDiffOn ℝ 1 (iteratedDerivWithin 2 f J) J :=
    ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hJ).mp hf).2
  have hf1 : ContDiffOn ℝ 1 (derivWithin f J) J :=
    hf.derivWithin hJ (show (1:WithTop ℕ∞)+1 ≤ 3 by norm_num)
  let q := iteratedDerivWithin 3 f J ∘ g
  let p := fun x => (derivWithin g I x)^3
  let z := fun x =>
    3*iteratedDerivWithin 2 f J (g x)*iteratedDerivWithin 2 g I x*derivWithin g I x +
      derivWithin f J (g x)*iteratedDerivWithin 3 g I x
  have hqc : ContinuousOn q I :=
    (hf.continuousOn_iteratedDerivWithin (by norm_num) hJ).comp hg1.continuousOn hm
  have hpc : ContDiffOn ℝ 1 p I := hp.pow 3
  have hzc : ContDiffOn ℝ 1 z I :=
    (((contDiffOn_const.mul (hf2.comp hg1 hm)).mul hg2).mul hp).add
      ((hf1.comp hg1 hm).mul hgD3)
  have hLip : holderSemi1 1 I g < ⊤ := ctxGc_c1_holder_finite hab le_rfl hg1
  have hq : holderSemi1 α I q < ⊤ :=
    ctxGc_holder_comp_finite hα.1 ENNReal.toReal_nonneg hm
      (fun x hx y hy => by
        simpa only [Real.rpow_one] using abs_sub_le_holderSemi1 hLip.ne hx hy) hH
  have hprod : holderSemi1 α I (fun x => q x*p x) < ⊤ :=
    ctxGc_holder_mul_finite isCompact_Icc hqc hpc.continuousOn hq
      (ctxGc_c1_holder_finite hab hα.2 hpc)
  have hsum : holderSemi1 α I (fun x => q x*p x+z x) < ⊤ :=
    ctxGc_holder_add_finite hprod (ctxGc_c1_holder_finite hab hα.2 hzc)
  have he : EqOn (iteratedDerivWithin 3 (f ∘ g) I) (fun x => q x*p x+z x) I := by
    intro x hx
    simpa only [q,p,z,Function.comp_apply,add_assoc] using
      iteratedDerivWithin_comp_three (hf _ (hm hx)) (hg3 _ hx) hJ hI hx hm
  have heH : holderSemi1 α I (iteratedDerivWithin 3 (f ∘ g) I) =
      holderSemi1 α I (fun x => q x*p x+z x) := by
    unfold holderSemi1
    apply iSup_congr
    intro x
    apply iSup_congr
    intro hx
    apply iSup_congr
    intro y
    apply iSup_congr
    intro hy
    rw [he hx,he hy]
  exact ⟨hf.comp hg3 hm,heH.symm ▸ hsum⟩

end CriticalCollapse.Cxo269
