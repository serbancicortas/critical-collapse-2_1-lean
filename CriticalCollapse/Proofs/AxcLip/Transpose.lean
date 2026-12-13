module

public import CriticalCollapse.Proofs.AxcLip.TransportStability

@[expose] public section

namespace CriticalCollapse.AxcLip

open Set MeasureTheory AxcK3Verified

/-- Interchanging the quadrant coordinates, the symmetry of T_P and T_Q
in CTMAIN-ORDER §B.3 L.261-L.263 and §B.4 L.316. -/
noncomputable def swapCoordinates : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.316):
the frozen second-coordinate derivative transforms to the first derivative. -/
theorem radiusA_swap {η a b κ : ℝ} (R : Radius η a b κ)
    {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    radiusA η (fun w => R.r (w.2, w.1)) z = radiusB η R.r (z.2, z.1) := by
  have hd := (R.regular.differentiableOn (by norm_num) (z.2, z.1) ⟨hz.2, hz.1⟩).hasFDerivWithinAt
  have hc := hd.comp z swapCoordinates.hasFDerivAt.hasFDerivWithinAt
    (fun (w : ℝ × ℝ) (hw : w ∈ quadrant η) =>
      show swapCoordinates w ∈ quadrant η from ⟨hw.2, hw.1⟩)
  have he := hc.fderivWithin (R.uniqueDiff z hz)
  change fderivWithin ℝ (fun w => R.r (w.2, w.1)) (quadrant η) z (0, 1) =
    fderivWithin ℝ R.r (quadrant η) (z.2, z.1) (1, 0)
  simpa [Function.comp_def, swapCoordinates] using
    congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) he

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.316):
the frozen first-coordinate derivative transforms to the second derivative. -/
theorem radiusB_swap {η a b κ : ℝ} (R : Radius η a b κ)
    {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    radiusB η (fun w => R.r (w.2, w.1)) z = radiusA η R.r (z.2, z.1) := by
  have hd := (R.regular.differentiableOn (by norm_num) (z.2, z.1) ⟨hz.2, hz.1⟩).hasFDerivWithinAt
  have hc := hd.comp z swapCoordinates.hasFDerivAt.hasFDerivWithinAt
    (fun (w : ℝ × ℝ) (hw : w ∈ quadrant η) =>
      show swapCoordinates w ∈ quadrant η from ⟨hw.2, hw.1⟩)
  have he := hc.fderivWithin (R.uniqueDiff z hz)
  change fderivWithin ℝ (fun w => R.r (w.2, w.1)) (quadrant η) z (1, 0) =
    fderivWithin ℝ R.r (quadrant η) (z.2, z.1) (0, 1)
  simpa [Function.comp_def, swapCoordinates] using
    congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0)) he

/-- The same source radius with x and y interchanged, preserving the
within-domain derivative convention; CTMAIN-ORDER §B.3 L.263 and §B.4 L.316. -/
noncomputable def transposeRadius {η a b κ : ℝ} (R : Radius η a b κ) : Radius η b a κ where
  r := fun z => R.r (z.2, z.1)
  eta_pos := R.eta_pos
  a_pos := R.b_pos
  b_pos := R.a_pos
  kappa_nonneg := R.kappa_nonneg
  kappa_le_half := R.kappa_le_half
  regular := R.regular.comp swapCoordinates.contDiff.contDiffOn (fun _ hz => ⟨hz.2, hz.1⟩)
  corner := R.corner
  bound_A := fun z hz => by rw [radiusA_swap R hz]; exact R.bound_B _ ⟨hz.2, hz.1⟩
  bound_B := fun z hz => by rw [radiusB_swap R hz]; exact R.bound_A _ ⟨hz.2, hz.1⟩

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.316):
the landed bounded-measurable source class is invariant under transposition. -/
theorem transportField_swap {η : ℝ} {p : ℝ × ℝ → ℝ} (hp : IsTransportField η p) :
    IsTransportField η (fun z => p (z.2, z.1)) := by
  classical
  refine ⟨?_, hp.2.choose, fun z hz => hp.2.choose_spec _ ⟨hz.2, hz.1⟩⟩
  have hm := hp.1.comp measurable_swap
  convert hm using 1
  funext z
  change (quadrant η).indicator (fun w => p (w.2, w.1)) z =
    (quadrant η).indicator p (z.2, z.1)
  by_cases hz : z ∈ quadrant η
  · have hs : (z.2, z.1) ∈ quadrant η := ⟨hz.2, hz.1⟩
    simp [hz, hs]
  · have hs : (z.2, z.1) ∉ quadrant η := fun h => hz ⟨h.2, h.1⟩
    simp [hz, hs]

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.316):
T_Q for the transposed radius is exactly T_P for the original radius. -/
theorem transportQ_swap {η a b κ : ℝ} (R : Radius η a b κ) (p : ℝ × ℝ → ℝ)
    (z : Punctured η) :
    transportQ η (transposeRadius R).r (fun w => p (w.2, w.1))
      ⟨(z.1.2, z.1.1), ⟨z.2.1.2, z.2.1.1⟩,
        fun he => z.2.2 (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))⟩ =
    transportP η R.r p z := by
  unfold transportQ transportP
  apply congrArg (fun v => v / Real.sqrt (R.r z.1))
  apply intervalIntegral.integral_congr
  intro t ht
  have htη : t ∈ Icc 0 η := by
    rw [uIcc_of_le z.2.1.2.1] at ht
    exact ⟨ht.1, ht.2.trans z.2.1.2.2⟩
  have he := radiusA_swap R (z := (t, z.1.1)) ⟨htη, z.2.1.1⟩
  simpa only [transposeRadius] using congrArg
    (fun v => v * p (z.1.1, t) / (2 * Real.sqrt (R.r (z.1.1, t)))) he

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.316):
the symmetric vertical transport has the same 6 gamma radius-Lipschitz bound. -/
theorem gtAxcLipschitz_transportP_radius {η a b m γ M d : ℝ}
    (R S : Radius η a b (1 / 50)) (hm : 0 < m) (hma : m ≤ a)
    (hγ : 1 ≤ γ) (hba : b / a ≤ γ) (hM : 0 ≤ M) (hd : 0 ≤ d)
    {p : ℝ × ℝ → ℝ} (hp : IsTransportField η p)
    (hpb : ∀ z ∈ quadrant η, |p z| ≤ M)
    (hΔr : ∀ z ∈ quadrant η, |R.r z - S.r z| ≤ z.1 * z.2 * d)
    (hΔB : ∀ z ∈ quadrant η, |radiusB η R.r z - radiusB η S.r z| ≤ z.2 * d)
    (z : Punctured η) :
    |transportP η R.r p z - transportP η S.r p z| ≤ 6 * γ * M * η * d / m := by
  let zs : Punctured η := ⟨(z.1.2, z.1.1), ⟨z.2.1.2, z.2.1.1⟩,
    fun he => z.2.2 (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))⟩
  have h := gtAxcLipschitz_transportQ_radius (transposeRadius R) (transposeRadius S)
    hm hma hγ hba hM hd (transportField_swap hp)
    (fun w hw => hpb (w.2, w.1) ⟨hw.2, hw.1⟩)
    (fun w hw => by simpa only [transposeRadius, mul_comm] using hΔr (w.2, w.1) ⟨hw.2, hw.1⟩)
    (fun w hw => by
      change |radiusA η (fun z => R.r (z.2, z.1)) w -
        radiusA η (fun z => S.r (z.2, z.1)) w| ≤ _
      rw [radiusA_swap R hw, radiusA_swap S hw]
      exact hΔB (w.2, w.1) ⟨hw.2, hw.1⟩) zs
  rw [transportQ_swap R p z, transportQ_swap S p z] at h
  exact h

end CriticalCollapse.AxcLip
