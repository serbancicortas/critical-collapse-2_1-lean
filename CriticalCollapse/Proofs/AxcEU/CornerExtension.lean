module

public import CriticalCollapse.Proofs.AxcEU.Restriction
public import CriticalCollapse.Proofs.AxcEU.CornerResidual

@[expose] public section

namespace CriticalCollapse.AxcEU

open AxcLip AxcK3Verified Set Filter Topology

/-- The punctured scalar has corner value c precisely when it tends to c
as x,y tend to zero from the quadrant; the epsilon-delta form is used in
CTMAIN-ORDER §B.4 step 7 L.335-L.337. -/
def HasCornerValue {η : ℝ} (f : Field η) (value : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ z : Domain η, z.1.1 ≤ δ → z.1.2 ≤ δ → |f z - value| < ε

/-- Extension of a punctured scalar field by its candidate corner value,
CTMAIN-ORDER §B.4 step 7 L.333-L.337. -/
noncomputable def cornerExtension {η : ℝ} (f : Field η) (value : ℝ) (z : ℝ × ℝ) : ℝ :=
  if z = (0, 0) then value else representative f z

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 7 L.337):
a punctured bounded continuous field with the prescribed corner limit
extends continuously to the entire closed quadrant. -/
theorem cornerExtension_continuousOn {η value : ℝ} (f : Field η) (h : HasCornerValue f value) :
    ContinuousOn (cornerExtension f value) (quadrant η) := by
  have hoff : ContinuousOn (cornerExtension f value) (quadrant η \ {(0, 0)}) :=
    (representative_sourceField f).1.congr (fun z hz => by simp [cornerExtension, show z ≠ (0, 0) from hz.2])
  intro z hz
  by_cases hn : z = (0, 0)
  · subst z
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := h ε hε
    refine ⟨δ, hδ, ?_⟩
    intro w hw hdist
    by_cases hn : w = (0, 0)
    · simp [cornerExtension, hn, hε]
    · have hmax : max w.1 w.2 < δ := by
        simpa only [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hw.1.1,
          abs_of_nonneg hw.2.1] using hdist
      have hh := hb ⟨w, hw, hn⟩ ((le_max_left _ _).trans hmax.le) ((le_max_right _ _).trans hmax.le)
      simpa [Real.dist_eq, cornerExtension, representative, hn, hw] using hh
  · have hmem : quadrant η \ {(0, 0)} ∈ 𝓝[quadrant η] z := by
      exact inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hn))
    exact (hoff z ⟨hz, hn⟩).mono_of_mem_nhdsWithin hmem

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 7 L.335):
uniformly small restricted sup norms imply the prescribed corner value. -/
theorem hasCornerValue_of_restrict_norm {η value : ℝ} (f : Field η)
    (h : ∀ ε > 0, ∃ (θ : ℝ) (hθη : θ ≤ η), 0 < θ ∧
      ‖restrictField hθη f - constantField θ value‖ < ε) :
    HasCornerValue f value := by
  intro ε hε
  obtain ⟨θ, hθη, hθ, hb⟩ := h ε hε
  refine ⟨θ, hθ, ?_⟩
  intro z hx hy
  let w : Domain θ := ⟨z.1, ⟨⟨z.2.1.1.1, hx⟩, ⟨z.2.1.2.1, hy⟩⟩, z.2.2⟩
  have hh := (restrictField hθη f - constantField θ value).norm_coe_le_norm w
  exact hh.trans_lt hb

end CriticalCollapse.AxcEU
