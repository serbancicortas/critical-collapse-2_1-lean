module

public import Mathlib
public import CriticalCollapse.Proofs.Elem.B0Par

@[expose] public section

namespace CriticalCollapse.CovRootA

open Set Filter Topology Elem

/-- Graph node COV-THRESH: every
fixed upper threshold persists when the negative initial cone moves toward zero.
The index may include the exterior threshold U_X after eta has been fixed. -/
theorem covThresh {ι : Sort*} {uIn0 u1 : ℝ} (hu1 : u1 ∈ Ioo uIn0 0)
    (U : ι → ℝ) (hsmall : ∀ i, |uIn0| ≤ U i) :
    |u1| < |uIn0| ∧ ∀ i, |u1| < U i := by
  have habs : |u1| < |uIn0| := by
    rw [abs_of_neg hu1.2, abs_of_neg (hu1.1.trans hu1.2)]
    linarith [hu1.1]
  exact ⟨habs, fun i => habs.trans_le (hsmall i)⟩

/-- Graph node COV-V6, numerical threshold transfer:
all fixed cone/width inequalities remain valid with V_6=V_0. Instantiating these
inequalities with the exterior bootstrap thresholds is a separate obligation. -/
theorem covV6_thresholds {ι : Sort*} {uIn0 u1 V0 : ℝ}
    (hu1 : u1 ∈ Ico uIn0 0) (U W : ι → ℝ)
    (hsmall : ∀ i, |uIn0| ≤ U i ∧ V0 ≤ W i) :
    ∃ V6 : ℝ, V6 = V0 ∧ ∀ i, |u1| ≤ U i ∧ V6 ≤ W i := by
  have habs : |u1| ≤ |uIn0| := by
    rw [abs_of_neg hu1.2, abs_of_neg (hu1.1.trans_lt hu1.2)]
    linarith [hu1.1]
  exact ⟨V0, rfl, fun i => ⟨habs.trans (hsmall i).1, (hsmall i).2⟩⟩

/-- Graph node COV-IVT: continuity and collapse of the
fixed exterior slice cover every radius strictly between zero and its initial value.
The background constants are fixed before the target radius is quantified. -/
theorem covIvt_of_inputs {n : ℕ} {uIn0 Vflat C_E : ℝ}
    {r : ℝ × ℝ → ℝ} (huIn0 : uIn0 < 0)
    (hCOVBGCONT : ContDiffOn ℝ 4 (fun u => r (u, Vflat)) (Ico uIn0 0))
    (hCOVBGLIM :
      (∀ u ∈ Ico uIn0 0,
        |u| / 2 ≤ r (u, Vflat) ∧
          r (u, Vflat) ≤ |u| / 2 + C_E * |u| ^ (b0c n ^ 2 + 2)) ∧
      Tendsto (fun u => r (u, Vflat)) (𝓝[<] 0) (𝓝 0)) :
    ∀ rIn ∈ Ioo 0 (r (uIn0, Vflat)),
      ∃ u1 ∈ Ioo uIn0 0, r (u1, Vflat) = rIn := by
  intro rIn hrIn
  have hevent : ∀ᶠ u in 𝓝[<] (0 : ℝ), r (u, Vflat) < rIn :=
    hCOVBGLIM.2.eventually (eventually_lt_nhds hrIn.1)
  have hleft : ∀ᶠ u in 𝓝[<] (0 : ℝ), uIn0 < u :=
    (eventually_gt_nhds huIn0).filter_mono nhdsWithin_le_nhds
  obtain ⟨u', hu', hu'0, hru'⟩ :=
    (hleft.and ((show ∀ᶠ u in 𝓝[<] (0 : ℝ), u < 0 from
      eventually_mem_nhdsWithin).and hevent)).exists
  have hc : ContinuousOn (fun u => r (u, Vflat)) (Icc uIn0 u') :=
    hCOVBGCONT.continuousOn.mono (fun u hu => ⟨hu.1, hu.2.trans_lt hu'0⟩)
  obtain ⟨u1, hu1, heq⟩ := intermediate_value_Icc' hu'.le hc
    (show rIn ∈ Icc (r (u', Vflat)) (r (uIn0, Vflat)) from ⟨hru'.le, hrIn.2.le⟩)
  refine ⟨u1, ⟨?_, hu1.2.trans_lt hu'0⟩, heq⟩
  exact lt_of_le_of_ne hu1.1 (fun h => by subst u1; exact hrIn.2.ne heq.symm)

end CriticalCollapse.CovRootA
