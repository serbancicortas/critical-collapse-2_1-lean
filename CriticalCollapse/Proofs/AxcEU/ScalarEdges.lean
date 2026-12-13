module

public import CriticalCollapse.Proofs.AxcEU.TransportFull

@[expose] public section

namespace CriticalCollapse.AxcEU

open AxcLip AxcK3Verified Set MeasureTheory

/-- The actual scalar edge primitives in H-E, CTMAIN-ORDER §B.1 L.222-L.224.
The reduced-map Edges carrier stores their derivatives; this unfrozen carrier
retains the prescribed values, including the common additive constant. -/
structure ScalarData (e : Edges) (ηe : ℝ) where
  φ₁ : ℝ → ℝ
  φ₂ : ℝ → ℝ
  regular₁ : ContDiffOn ℝ 1 φ₁ (Icc 0 ηe)
  regular₂ : ContDiffOn ℝ 1 φ₂ (Icc 0 ηe)
  corner : φ₁ 0 = φ₂ 0
  p₁ : ∀ x ∈ Icc 0 ηe, e.p₁ x = -derivWithin φ₁ (Icc 0 ηe) x
  q₂ : ∀ y ∈ Icc 0 ηe, e.q₂ y = derivWithin φ₂ (Icc 0 ηe) y

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 L.339):
the full P field restricts to the prescribed tangential incoming derivative. -/
theorem ifSystem_P_edge {e : Edges} {η ηe a b E₀ Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (Q : Field η) (h : IsIFSystem e ηe Λ U Q)
    {x : ℝ} (hx : x ∈ Icc 0 η) :
    cornerExtension U.p (e.p₁ 0) (x, 0) = e.p₁ x := by
  by_cases hn : x = 0
  · simp [hn, cornerExtension]
  · have hz : (x, 0) ∈ quadrant η := ⟨hx, ⟨le_rfl, hη.le⟩⟩
    have hz0 : (x, (0 : ℝ)) ≠ (0, 0) := fun heq => hn (congrArg Prod.fst heq)
    have hh := ifSystem_transportP_full he hη hηe U Q h (z := (x, 0)) hz
    rw [intervalIntegral.integral_same, add_zero, ← (reconstructedR_edges he U x 0).1] at hh
    exact mul_left_cancel₀ (Real.sqrt_pos.mpr (h.radius_pos ⟨(x, 0), hz, hz0⟩)).ne' hh

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 L.339):
the full Q field has the prescribed outgoing tangential derivative. -/
theorem ifSystem_Q_edge {e : Edges} {η ηe a b E₀ Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (Q : Field η) (h : IsIFSystem e ηe Λ U Q)
    {y : ℝ} (hy : y ∈ Icc 0 η) :
    cornerExtension Q (e.q₂ 0) (0, y) = e.q₂ y := by
  by_cases hn : y = 0
  · simp [hn, cornerExtension]
  · have hz : (0, y) ∈ quadrant η := ⟨⟨le_rfl, hη.le⟩, hy⟩
    have hz0 : ((0 : ℝ), y) ≠ (0, 0) := fun heq => hn (congrArg Prod.snd heq)
    have hh := ifSystem_transportQ_full he hη hηe U Q h (z := (0, y)) hz
    rw [intervalIntegral.integral_same, add_zero, ← (reconstructedR_edges he U 0 y).2] at hh
    exact mul_left_cancel₀ (Real.sqrt_pos.mpr (h.radius_pos ⟨(0, y), hz, hz0⟩)).ne' hh

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 L.339):
FTC for a prescribed C1 scalar edge uses the derivative within the
original data interval, even when the integration endpoint is smaller. -/
theorem scalar_edge_FTC {ηe x : ℝ} {f : ℝ → ℝ} (hηe : 0 < ηe)
    (hf : ContDiffOn ℝ 1 f (Icc 0 ηe)) (hx : x ∈ Icc 0 ηe) :
    (∫ t in (0 : ℝ)..x, derivWithin f (Icc 0 ηe) t) = f x - f 0 := by
  have hc := hf.continuousOn_derivWithin (uniqueDiffOn_Icc hηe) (by norm_num)
  have hm : Icc (0 : ℝ) x ⊆ Icc 0 ηe := Icc_subset_Icc_right hx.2
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 (hf.continuousOn.mono hm) _
    ((hc.mono hm).intervalIntegrable_of_Icc (μ := volume) hx.1)
  intro t ht
  exact (hf.differentiableOn (by norm_num) t ⟨ht.1.le, ht.2.le.trans hx.2⟩).hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds ht.1 (ht.2.trans_le hx.2))

end CriticalCollapse.AxcEU
