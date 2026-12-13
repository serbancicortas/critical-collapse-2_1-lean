module

public import CriticalCollapse.Proofs.Bpx292.Family
public import CriticalCollapse.Proofs.GtCore148.GoursatEdges
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section
namespace CriticalCollapse.Bpx292
open Set Filter Topology MeasureTheory GtCore148

/-- BP-EXIST-lam's outgoing log-lapse, fixed by Ray-v and the centre
normalization.
All data derivatives are taken within the closed radial data interval. -/
noncomputable def coneLogLapse (rIn : ℝ) (φd : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..(v / 2), s * (derivWithin φd (Icc 0 rIn) s)^2

/-- BP-EXIST-lam's outgoing Goursat data `(r, log Ω², φ)`
. -/
noncomputable def coneGoursatData (rIn : ℝ) (φd : ℝ → ℝ) (v : ℝ) : ℝ × ℝ × ℝ :=
  (v / 2, coneLogLapse rIn φd v, φd (v / 2))

/-- BP-EXIST-lam, step 1: the closed-interval
primitive has the expected one-sided derivatives at both endpoints. -/
theorem primitive_hasDerivWithinAt {R : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 R)) {x : ℝ} (hx : x ∈ Icc 0 R) :
    HasDerivWithinAt (fun x => ∫ s in (0 : ℝ)..x, g s) (g x) (Icc 0 R) x := by
  have : Fact (x ∈ Icc 0 R) := ⟨hx⟩
  have hInt : IntervalIntegrable g volume 0 x :=
    (hg.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc (μ := volume) hx.1
  exact intervalIntegral.integral_hasDerivWithinAt_right
    (s := Icc 0 R) (t := Icc 0 R) hInt
    (hg.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc x)
    (hg.continuousWithinAt hx)

/-- BP-EXIST-lam, step 1: integrating a
classical C² integrand on its closed interval gives a classical C³ primitive. -/
theorem primitive_contDiffOn_three {R : ℝ} (hR : 0 < R) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Icc 0 R)) :
    ContDiffOn ℝ 3 (fun x => ∫ s in (0 : ℝ)..x, g s) (Icc 0 R) := by
  have hd := fun x hx => primitive_hasDerivWithinAt hg.continuousOn (x := x) hx
  have he : EqOn (derivWithin (fun x => ∫ s in (0 : ℝ)..x, g s) (Icc 0 R)) g (Icc 0 R) :=
    fun x hx => (hd x hx).derivWithin (uniqueDiffOn_Icc hR x hx)
  exact (contDiffOn_succ_iff_derivWithin (n := 2) (uniqueDiffOn_Icc hR)).mpr
    ⟨fun x hx => (hd x hx).differentiableWithinAt, by norm_num, hg.congr he⟩

/-- BP-EXIST-lam, step 1: the outgoing
Goursat data are C³, their radius is C⁴, and they satisfy Ray-v, using only
ContDiffOn on the source's closed radial interval. -/
theorem bpExistLam_coneData {R : ℝ} (hR : 0 < R) {φd : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 3 φd (Icc 0 R)) :
    ContDiffOn ℝ 3 (coneGoursatData R φd) (Icc 0 (2 * R)) ∧
    ContDiffOn ℝ 4 (fun v => (coneGoursatData R φd v).1) (Icc 0 (2 * R)) ∧
    ∀ v ∈ Icc 0 (2 * R), edgeRay (Icc 0 (2 * R)) (coneGoursatData R φd) v = 0 := by
  have h2R : 0 < 2 * R := by positivity
  have hmap : MapsTo (fun v : ℝ => v / 2) (Icc 0 (2 * R)) (Icc 0 R) := by
    intro v hv
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hφ' : ContDiffOn ℝ 2 (derivWithin φd (Icc 0 R)) (Icc 0 R) :=
    hφ.derivWithin (uniqueDiffOn_Icc hR) (by norm_num)
  have hg : ContDiffOn ℝ 2 (fun s : ℝ => s * (derivWithin φd (Icc 0 R) s)^2) (Icc 0 R) :=
    contDiffOn_id.mul (hφ'.pow 2)
  have hp := primitive_contDiffOn_three hR hg
  have hhalf : ∀ v : ℝ, HasDerivAt (fun t : ℝ => t / 2) (1 / 2) v :=
    fun v => (hasDerivAt_id v).div_const 2
  have hhalfW : EqOn (derivWithin (fun v : ℝ => v / 2) (Icc 0 (2 * R)))
      (fun _ => 1 / 2) (Icc 0 (2 * R)) :=
    fun v hv => (hhalf v).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc h2R v hv)
  have hlog : ContDiffOn ℝ 3 (coneLogLapse R φd) (Icc 0 (2 * R)) :=
    hp.comp (by fun_prop) hmap
  refine ⟨(show ContDiffOn ℝ 3 (fun v : ℝ => v / 2) (Icc 0 (2 * R)) from by fun_prop).prodMk
    (hlog.prodMk (hφ.comp (by fun_prop) hmap)), by dsimp [coneGoursatData]; fun_prop, ?_⟩
  intro v hv
  have hφderiv : derivWithin (fun v => φd (v / 2)) (Icc 0 (2 * R)) v =
      derivWithin φd (Icc 0 R) (v / 2) / 2 := by
    have ho := (hφ.differentiableOn (by norm_num) _ (hmap hv)).hasDerivWithinAt
    have hc := ho.comp v (hhalf v).hasDerivWithinAt hmap
    simpa only [Function.comp_def, div_eq_mul_inv, one_mul] using hc.derivWithin (uniqueDiffOn_Icc h2R v hv)
  have hlogderiv : derivWithin (coneLogLapse R φd) (Icc 0 (2 * R)) v =
      (v / 2) * (derivWithin φd (Icc 0 R) (v / 2))^2 / 2 := by
    change derivWithin (fun t : ℝ => ∫ s in (0 : ℝ)..(t / 2),
      s * (derivWithin φd (Icc 0 R) s)^2) (Icc 0 (2 * R)) v = _
    have ho := primitive_hasDerivWithinAt hg.continuousOn (hmap hv)
    have hc := ho.comp v (hhalf v).hasDerivWithinAt hmap
    simpa only [coneLogLapse, Function.comp_def, div_eq_mul_inv, one_mul] using hc.derivWithin (uniqueDiffOn_Icc h2R v hv)
  have hrad2 : iteratedDerivWithin 2 (fun v : ℝ => v / 2) (Icc 0 (2 * R)) v = 0 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
    rw [derivWithin_congr hhalfW (hhalfW hv)]
    simp
  simp only [edgeRay, coneGoursatData, hrad2, hhalfW hv, hφderiv, hlogderiv]
  ring

end CriticalCollapse.Bpx292
