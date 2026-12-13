module

public import CriticalCollapse.Proofs.AxcLip.Reconstruction
public import CriticalCollapse.Proofs.AxcLip.RectangleCalculus
public import CriticalCollapse.Proofs.AxcLip.Transpose

@[expose] public section

namespace CriticalCollapse.AxcLip

open Set MeasureTheory AxcK3Verified

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 1, L.299):
the bounded continuous-off-corner source has a classical C1 rectangular
primitive on the closed quadrant, using within-domain derivatives. -/
theorem rectangleIntegral_contDiffOn {η M : ℝ} (hη : 0 < η)
    {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hc : ContinuousOn g (quadrant η \ {(0, 0)})) (hb : ∀ z, |g z| ≤ M) :
    ContDiffOn ℝ 1 (rectangleIntegral g) (quadrant η) := by
  have hUD : UniqueDiffOn ℝ (quadrant η) := (uniqueDiffOn_Icc hη).prod (uniqueDiffOn_Icc hη)
  change ContDiffOn ℝ ((0 : WithTop ENat) + 1) (rectangleIntegral g) (quadrant η)
  rw [contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hUD]
  refine ⟨by simp, (fun z => primitiveY g z • ContinuousLinearMap.fst ℝ ℝ ℝ +
    primitiveX g z • ContinuousLinearMap.snd ℝ ℝ ℝ), contDiffOn_zero.mpr ?_, ?_⟩
  · exact ((primitiveY_continuousOn hη.le hg hc hb).smul continuousOn_const).add
      ((primitiveX_continuousOn hη.le hg hc hb).smul continuousOn_const)
  · intro z hz
    exact rectangleIntegral_hasFDerivWithinAt hη hg hc hb hz

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.299):
the reconstructed radius has the explicit Frechet derivative on Q_eta. -/
theorem reconstructedR_hasFDerivWithinAt {e : Edges} {η ηe a b E₀ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    HasFDerivWithinAt (reconstructedR e U)
      (coefficientB e ηe U z • ContinuousLinearMap.fst ℝ ℝ ℝ +
        coefficientA e ηe U z • ContinuousLinearMap.snd ℝ ℝ ℝ) (quadrant η) z := by
  have hx := ((he.r₁_regular.differentiableOn (by norm_num)) z.1
    ⟨hz.1.1, hz.1.2.trans hηe⟩).hasDerivWithinAt
  have hy := ((he.r₂_regular.differentiableOn (by norm_num)) z.2
    ⟨hz.2.1, hz.2.2.trans hηe⟩).hasDerivWithinAt
  have hdx := hx.comp_hasFDerivWithinAt z
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.hasFDerivWithinAt
    (fun (w : ℝ × ℝ) (hw : w ∈ quadrant η) => ⟨hw.1.1, hw.1.2.trans hηe⟩)
  have hdy := hy.comp_hasFDerivWithinAt z
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.hasFDerivWithinAt
    (fun (w : ℝ × ℝ) (hw : w ∈ quadrant η) => ⟨hw.2.1, hw.2.2.trans hηe⟩)
  have hd := rectangleIntegral_hasFDerivWithinAt hη (representative_measurable hη.le U.gr)
    (representative_sourceField U.gr).1 (representative_abs_le_norm U.gr) hz
  have heq :
      (derivWithin e.r₁ (Icc 0 ηe) z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        derivWithin e.r₂ (Icc 0 ηe) z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) +
      (primitiveY (representative U.gr) z • ContinuousLinearMap.fst ℝ ℝ ℝ +
        primitiveX (representative U.gr) z • ContinuousLinearMap.snd ℝ ℝ ℝ) =
      coefficientB e ηe U z • ContinuousLinearMap.fst ℝ ℝ ℝ +
        coefficientA e ηe U z • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    simp only [coefficientA, coefficientB, primitiveX, primitiveY, add_smul]
    abel
  convert ((hdx.add hdy).add hd).congr_fderiv heq using 1; rfl

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.299):
the explicit A_U is exactly the frozen within-quadrant partialV of r_U. -/
theorem reconstructedR_A {e : Edges} {η ηe a b E₀ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    radiusA η (reconstructedR e U) z = coefficientA e ηe U z := by
  have hd := reconstructedR_hasFDerivWithinAt he hη hηe U hz
  have heq := hd.fderivWithin (((uniqueDiffOn_Icc hη).prod (uniqueDiffOn_Icc hη)) z hz)
  change fderivWithin ℝ (reconstructedR e U) (quadrant η) z (0, 1) = _
  rw [heq]
  simp

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.299):
the explicit B_U is exactly the frozen within-quadrant partialU of r_U. -/
theorem reconstructedR_B {e : Edges} {η ηe a b E₀ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    radiusB η (reconstructedR e U) z = coefficientB e ηe U z := by
  have hd := reconstructedR_hasFDerivWithinAt he hη hηe U hz
  have heq := hd.fderivWithin (((uniqueDiffOn_Icc hη).prod (uniqueDiffOn_Icc hη)) z hz)
  change fderivWithin ℝ (reconstructedR e U) (quadrant η) z (1, 0) = _
  rw [heq]
  simp

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 1, L.299):
r_U is classical C1 on the entire closed quadrant. -/
theorem reconstructedR_contDiffOn {e : Edges} {η ηe a b E₀ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) : ContDiffOn ℝ 1 (reconstructedR e U) (quadrant η) := by
  have hx : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => e.r₁ z.1) (quadrant η) :=
    (he.r₁_regular.of_le (by norm_num)).comp contDiffOn_fst
      (fun z hz => ⟨hz.1.1, hz.1.2.trans hηe⟩)
  have hy : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => e.r₂ z.2) (quadrant η) :=
    (he.r₂_regular.of_le (by norm_num)).comp contDiffOn_snd
      (fun z hz => ⟨hz.2.1, hz.2.2.trans hηe⟩)
  exact (hx.add hy).add (rectangleIntegral_contDiffOn hη
    (representative_measurable hη.le U.gr) (representative_sourceField U.gr).1
    (representative_abs_le_norm U.gr))

/-- The actual reconstructed radius as a landed Lemma-G/Lemma-K radius,
CTMAIN-ORDER §B.4 step 2 L.305. All properties follow from H-E, ball
membership, and the source smallness condition; none is an added input. -/
noncomputable def reconstructedRadius {e : Edges} {η ηe a b E₀ PiBound G : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hsmall : (E₀ + G) * η ≤ (1 / 50) * min a b) : Radius η a b (1 / 50) where
  r := reconstructedR e U
  eta_pos := hη
  a_pos := he.a_pos
  b_pos := he.b_pos
  kappa_nonneg := by norm_num
  kappa_le_half := by norm_num
  regular := reconstructedR_contDiffOn he hη hηe U
  corner := by simp [reconstructedR, rectangleIntegral, he.r₁_corner, he.r₂_corner]
  bound_A := fun z hz => by
    rw [reconstructedR_A he hη hηe U hz]
    have h := (abs_le.mp (gtAxcLipschitz_coefficient_bounds he hηe hU hsmall hz.1 hz.2).1)
    constructor <;> linarith [h.1, h.2]
  bound_B := fun z hz => by
    rw [reconstructedR_B he hη hηe U hz]
    have h := (abs_le.mp (gtAxcLipschitz_coefficient_bounds he hηe hU hsmall hz.1 hz.2).2)
    constructor <;> linarith [h.1, h.2]

end CriticalCollapse.AxcLip
