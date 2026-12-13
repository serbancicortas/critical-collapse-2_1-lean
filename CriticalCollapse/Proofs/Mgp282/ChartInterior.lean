module

public import CriticalCollapse.Proofs.Mgp282.FlowCalculus
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set Filter Topology

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L628): a C¹ chart with a
C¹ left inverse preserves ambient interior. This supplies the open domains
on which the distributional change of variables is carried out. -/
lemma chart_maps_interior {V U : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ × ℝ}
    (hu : UniqueDiffOn ℝ V) (hf : ContDiffOn ℝ 1 f V) (hg : ContDiffOn ℝ 1 g U)
    (hm : MapsTo f V U) (hl : LeftInvOn g f V) :
    MapsTo f (interior V) (interior U) := by
  intro p hp
  have hpV := interior_subset hp
  have hdf := (hf.differentiableOn (by norm_num) p hpV).hasFDerivWithinAt
  have hdg := (hg.differentiableOn (by norm_num) _ (hm hpV)).hasFDerivWithinAt
  have hc := hdg.comp p hdf hm
  have hid := hc.congr (fun q hq => (hl hq).symm) (hl hpV).symm
  have he := hid.fderivWithin (hu p hpV)
  change fderivWithin ℝ id V p = _ at he
  rw [fderivWithin_id (hu p hpV),
    fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hp)] at he
  have hinj : Function.Injective (fderiv ℝ f p) := by
    intro x y hxy
    have hh := congrArg (fderivWithin ℝ g U (f p)) hxy
    have hx := congrArg (fun A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => A x) he
    have hy := congrArg (fun A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => A y) he
    simpa only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] using hx.trans (hh.trans hy.symm)
  have hsurj : Function.Surjective (fderiv ℝ f p) :=
    LinearMap.surjective_of_injective hinj
  have hstrict := ((hf p hpV).contDiffAt (mem_interior_iff_mem_nhds.mp hp)).hasStrictFDerivAt (by norm_num)
  have hnh := hstrict.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hsurj)
  apply mem_interior_iff_mem_nhds.mpr
  have hIm : f '' V ∈ 𝓝 (f p) := by
    rw [← hnh]
    exact image_mem_map (mem_interior_iff_mem_nhds.mp hp)
  exact mem_of_superset hIm (image_subset_iff.mpr hm)

end CriticalCollapse.Mgp282
