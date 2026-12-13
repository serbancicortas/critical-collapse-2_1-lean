module

public import CriticalCollapse.Proofs.LocexLean.EnergySource

@[expose] public section

namespace CriticalCollapse.LocexLean

open Set Filter MeasureTheory Topology Loc4 Loc4b

/-- Graph node LOCEX-E: zero slice energies force
a C¹ scalar with zero centre trace to vanish on the full closed trapezoid.
This is the analytic conclusion needed after applying Gronwall to a difference. -/
theorem locexE_zeroEnergy_implies_zero {u v : ℝ} (huv : u < v) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (energyTrapezoid u v))
    (hcentre : ∀ t ∈ Icc u v, φ (0,t) = 0)
    (henergy : ∀ s ∈ Icc 0 ((v-u)/2), realSliceEnergy u v φ s = 0) :
    ∀ q ∈ energyTrapezoid u v, φ q = 0 := by
  let T := energyTrapezoid u v
  have hT : UniqueDiffOn ℝ T := by
    rw [show T = deltaJ u (v-u) from locexE_trapezoid_eq_deltaJ u v]
    exact uniqueDiffOn_deltaJ u (sub_pos.mpr huv)
  have hcl : T ⊆ closure (interior T) := by
    rw [show T = deltaJ u (v-u) from locexE_trapezoid_eq_deltaJ u v]
    exact subset_closure_interior_deltaJ u (sub_pos.mpr huv)
  have hu : ContinuousOn (partialU T φ) T :=
    (contDiffOn_dirD (e := (1,0)) (n := 0) hT hφ).continuousOn
  have hv : ContinuousOn (partialV T φ) T :=
    (contDiffOn_dirD (e := (0,1)) (n := 0) hT hφ).continuousOn
  have hP : ContinuousOn (energyDensity T φ) T := (hu.pow 2).add (hv.pow 2)
  have hgrad : ∀ q ∈ interior T, partialU T φ q = 0 ∧ partialV T φ q = 0 := by
    intro q hq
    have hqt := interior_subset hq
    have hnh := mem_interior_iff_mem_nhds.mp hq
    have ht : Icc (u+q.1) (v-q.1) ∈ 𝓝 q.2 :=
      Filter.mem_of_superset
        ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hnh)
        (fun t ht => ⟨ht.2.1,ht.2.2⟩)
    obtain ⟨htlo,hthi⟩ := Icc_mem_nhds_iff.mp ht
    have hab : u+q.1 < v-q.1 := htlo.trans hthi
    have hline : MapsTo (fun t => (q.1,t)) (Icc (u+q.1) (v-q.1)) T :=
      fun t ht => ⟨hqt.1,ht.1,ht.2⟩
    have hc : ContinuousOn (fun t => energyDensity T φ (q.1,t)) (Icc (u+q.1) (v-q.1)) :=
      hP.comp (by fun_prop) hline
    have hn : 0 ≤ᵐ[volume.restrict (Ioc (u+q.1) (v-q.1))]
        (fun t => energyDensity T φ (q.1,t)) :=
      ae_restrict_of_ae (Eventually.of_forall (fun t => add_nonneg (sq_nonneg _) (sq_nonneg _)))
    have hz := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab.le hn
      (hc.intervalIntegrable_of_Icc hab.le)).mp
      (henergy q.1 ⟨hqt.1,by linarith [hqt.2.1,hqt.2.2]⟩)
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hz
    have hon := Measure.eqOn_Icc_of_ae_eq volume hab.ne hz hc continuousOn_const
    have hp0 := hon ⟨htlo.le,hthi.le⟩
    change partialU T φ q ^ 2+partialV T φ q ^ 2 = 0 at hp0
    constructor <;> nlinarith [sq_nonneg (partialU T φ q),sq_nonneg (partialV T φ q)]
  have hui : EqOn (partialU T φ) 0 (interior T) := fun q hq => (hgrad q hq).1
  have hvi : EqOn (partialV T φ) 0 (interior T) := fun q hq => (hgrad q hq).2
  have hu0 : EqOn (partialU T φ) 0 T := hui.of_subset_closure hu continuousOn_const interior_subset hcl
  have hv0 : EqOn (partialV T φ) 0 T := hvi.of_subset_closure hv continuousOn_const interior_subset hcl
  have hd : ∀ q ∈ T, fderivWithin ℝ φ T q = 0 := by
    intro q hq
    apply ContinuousLinearMap.ext
    intro w
    have he := CentreExt.clm_apply_pair (fderivWithin ℝ φ T q) w.1 w.2
    change fderivWithin ℝ φ T q w = w.1*partialU T φ q+w.2*partialV T φ q at he
    rw [hu0 hq,hv0 hq] at he
    simpa using he
  have hconv : Convex ℝ T := by
    rw [show T = deltaJ u (v-u) from locexE_trapezoid_eq_deltaJ u v]
    exact convex_deltaJ u (v-u)
  have hstart : ((0 : ℝ),u) ∈ T := ⟨le_rfl,by simp,by simpa using huv.le⟩
  intro q hq
  have he := hconv.is_const_of_fderivWithin_eq_zero (hφ.differentiableOn (by norm_num)) hd hq hstart
  rwa [hcentre u ⟨le_rfl,huv.le⟩] at he

end CriticalCollapse.LocexLean
