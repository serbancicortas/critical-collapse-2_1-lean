module

public import CriticalCollapse.Proofs.Core239.PinnedBall
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

@[expose] public section
namespace CriticalCollapse.Core239
open Set Filter Topology YClass intervalIntegral

/-- The second jet of the second-order Taylor extension G₀ of CTX-VC
: the old second derivative is continued constantly
beyond η. Clamping below zero only supplies an irrelevant total extension. -/
noncomputable def taylorSecond (η : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDerivWithin 2 F (Icc 0 η) (max 0 (min η x))

/-- The first jet of the same G₀, obtained by
integrating its continuous second jet from the old vertex. -/
noncomputable def taylorFirst (η : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  derivWithin F (Icc 0 η) 0 + ∫ t in (0 : ℝ)..x, taylorSecond η F t

/-- CTX-VC's second-order Taylor extension G₀,
implemented by twice integrating its constant continuation of F″.
On the old interval it is F; beyond η it is the Taylor polynomial. -/
noncomputable def taylorExtension (η : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  F 0 + ∫ t in (0 : ℝ)..x, taylorFirst η F t

/-- Graph node CTX-VC, nonempty-ball step: the
continued second jet is continuous using only old within-domain C². -/
theorem taylorSecond_continuous {η : ℝ} (hη : 0 < η) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (Icc 0 η)) : Continuous (taylorSecond η F) := by
  have hc := hF.continuousOn_iteratedDerivWithin (m := 2) le_rfl (uniqueDiffOn_Icc hη)
  change Continuous ((fun x : Icc (0 : ℝ) η => iteratedDerivWithin 2 F (Icc 0 η) x) ∘
    projIcc 0 η hη.le)
  exact hc.domRestrict.comp continuous_projIcc

/-- Graph node CTX-VC, nonempty-ball step: on
the old interval the second jet is unchanged. -/
theorem taylorSecond_eq {η x : ℝ} {F : ℝ → ℝ} (hx : x ∈ Icc 0 η) :
    taylorSecond η F x = iteratedDerivWithin 2 F (Icc 0 η) x := by
  simp only [taylorSecond, min_eq_right hx.2, max_eq_right hx.1]

/-- Graph node CTX-VC, nonempty-ball step:
the integral implementation has exactly the three source Taylor jets
and agrees with F on the whole old closed interval. -/
theorem taylorExtension_jets {η : ℝ} (hη : 0 < η) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (Icc 0 η)) :
    ContDiff ℝ 2 (taylorExtension η F) ∧
    (∀ x, HasDerivAt (taylorExtension η F) (taylorFirst η F x) x) ∧
    (∀ x, HasDerivAt (taylorFirst η F) (taylorSecond η F x) x) ∧
    EqOn (taylorExtension η F) F (Icc 0 η) ∧
    EqOn (taylorFirst η F) (derivWithin F (Icc 0 η)) (Icc 0 η) := by
  have hq := taylorSecond_continuous hη hF
  have hd1 (x : ℝ) : HasDerivAt (taylorFirst η F) (taylorSecond η F x) x := by
    simpa only [taylorFirst] using! (hq.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add
      (derivWithin F (Icc 0 η) 0)
  have hc1 : Continuous (taylorFirst η F) := continuous_iff_continuousAt.mpr fun x => (hd1 x).continuousAt
  have hd0 (x : ℝ) : HasDerivAt (taylorExtension η F) (taylorFirst η F x) x := by
    simpa only [taylorExtension] using! (hc1.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add (F 0)
  have hr1 : ContDiff ℝ 1 (taylorFirst η F) := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun x => (hd1 x).differentiableAt, by
      have he : deriv (taylorFirst η F) = taylorSecond η F := funext fun x => (hd1 x).deriv
      rw [he]; exact hq⟩
  have hr0 : ContDiff ℝ 2 (taylorExtension η F) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    exact ⟨fun x => (hd0 x).differentiableAt, by simp, by
      have he : deriv (taylorExtension η F) = taylorFirst η F := funext fun x => (hd0 x).deriv
      rw [he]; exact hr1⟩
  have hpin1 : EqOn (taylorFirst η F) (derivWithin F (Icc 0 η)) (Icc 0 η) := by
    intro x hx
    have hFd := hF.derivWithin (uniqueDiffOn_Icc hη) (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)
    have he : ∫ t in (0 : ℝ)..x, taylorSecond η F t =
        derivWithin F (Icc 0 η) x - derivWithin F (Icc 0 η) 0 := by
      apply integral_eq_sub_of_hasDerivAt_of_le hx.1
        (hFd.continuousOn.mono (Icc_subset_Icc_right hx.2)) _ (hq.intervalIntegrable 0 x)
      intro z hz
      have hzη : z ∈ Ioo 0 η := ⟨hz.1, hz.2.trans_le hx.2⟩
      have hd := (hFd.differentiableOn one_ne_zero z (Ioo_subset_Icc_self hzη)).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds hzη.1 hzη.2)
      rw [taylorSecond_eq (Ioo_subset_Icc_self hzη), show (2 : ℕ) = 1 + 1 from rfl,
        iteratedDerivWithin_succ, iteratedDerivWithin_one]
      exact hd
    unfold taylorFirst
    rw [he]
    ring
  have hpin0 : EqOn (taylorExtension η F) F (Icc 0 η) := by
    intro x hx
    have he : ∫ t in (0 : ℝ)..x, taylorFirst η F t = F x - F 0 := by
      apply integral_eq_sub_of_hasDerivAt_of_le hx.1
        (hF.continuousOn.mono (Icc_subset_Icc_right hx.2)) _ (hc1.intervalIntegrable 0 x)
      intro z hz
      have hzη : z ∈ Ioo 0 η := ⟨hz.1, hz.2.trans_le hx.2⟩
      rw [hpin1 (Ioo_subset_Icc_self hzη)]
      exact (hF.differentiableOn two_ne_zero z (Ioo_subset_Icc_self hzη)).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds hzη.1 hzη.2)
    unfold taylorExtension
    rw [he]
    ring
  exact ⟨hr0, hd0, hd1, hpin0, hpin1⟩

end CriticalCollapse.Core239
