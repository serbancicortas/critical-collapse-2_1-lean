module

public import CriticalCollapse.Proofs.PsiP199.Core
public import CriticalCollapse.Proofs.Elem.DataMass

@[expose] public section

namespace CriticalCollapse.PsiP199

open Set MeasureTheory Filter Topology intervalIntegral

/-- The `C³([0,R])` norm of the data `φ_d`, denoted `‖φ_d‖_{C³}`: the supremum over
`[0,R]` of `|φ_d|, |φ_d'|, |φ_d''|, |φ_d'''|`, all derivatives within `[0,R]`. -/
noncomputable def c3Norm (R : ℝ) (φd : ℝ → ℝ) : ℝ :=
  sSup ((fun s => max (max |φd s| |derivWithin φd (Icc 0 R) s|)
      (max |derivWithin (derivWithin φd (Icc 0 R)) (Icc 0 R) s|
        |derivWithin (derivWithin (derivWithin φd (Icc 0 R)) (Icc 0 R)) (Icc 0 R) s|)) '' Icc 0 R)

/-- Data-only constant `exp(R²N²)`, a bound for the data lapse `Ω_d²` (`N = ‖φ_d‖_{C³}`). -/
noncomputable def coneLapseBound (N R : ℝ) : ℝ := Real.exp (R ^ 2 * N ^ 2)

/-- Data-only bound for `γ̄ = 1 + 2|Λ|∫₀ˢ Ω_d² t dt` on `[0,R]` (`lam = |Λ|`). -/
noncomputable def coneGamBarBound (N lam R : ℝ) : ℝ := 1 + 2 * lam * coneLapseBound N R * R ^ 2

/-- Data-only bound for `∂_s γ̄ = 2|Λ| Ω_d² s` on `[0,R]`. -/
noncomputable def coneGamBarD1Bound (N lam R : ℝ) : ℝ := 2 * lam * coneLapseBound N R * R

/-- Data-only bound for `∂_s² γ̄` on `[0,R]`. -/
noncomputable def coneGamBarD2Bound (N lam R : ℝ) : ℝ :=
  2 * lam * (coneLapseBound N R * R ^ 2 * N ^ 2 + coneLapseBound N R)

/-- Data-only bound for `|f'|` on the data cone, `f = γ̄ φ_d'`, in terms of `(‖φ_d‖_{C³}, |Λ|, R)`. -/
noncomputable def dataConeD1Bound (N lam R : ℝ) : ℝ :=
  (coneGamBarD1Bound N lam R + coneGamBarBound N lam R) * N

/-- Data-only bound for `|f''|` on the data cone, `f = γ̄ φ_d'`. -/
noncomputable def dataConeD2Bound (N lam R : ℝ) : ℝ :=
  (coneGamBarD2Bound N lam R + 2 * coneGamBarD1Bound N lam R + coneGamBarBound N lam R) * N

/-- Data-only bound `C(‖φ_d‖_{C³}, |Λ|, R)` for `∂_r² avg_r f` on the data cone
(`f = γ̄ φ_d'`). -/
noncomputable def dataConeAvgBound (N lam R : ℝ) : ℝ := dataConeD2Bound N lam R

/-- Data-only constant `C(‖φ_d‖_{C³}, |Λ|, R)` in `|∂_rΨ| ≤ C √r` on the data cone. -/
noncomputable def dataConePsiBound (N lam R : ℝ) : ℝ :=
  3 / 2 * dataConeD1Bound N lam R + R * dataConeD2Bound N lam R

/-- The data-only bound `C(‖φ_d‖_{C³}, |Λ|, R)` of for
`I_Ψ^C = ∫₀^{u*/2} r^{-σ} (∂_rΨ)²(0,r) dr` (uniform in `σ ∈ [0,1]`); its arguments are exactly
`(‖φ_d‖_{C³([0,R])}, |Λ|, R)`. -/
noncomputable def dataConeInitialBound (N lam R : ℝ) : ℝ :=
  dataConePsiBound N lam R ^ 2 * max 1 R * R

/-- FTC for a primitive of a continuous function, within `[0,R]`. -/
lemma hasDerivWithinAt_primitive {R : ℝ} {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 R)) {x : ℝ}
    (hx : x ∈ Icc 0 R) :
    HasDerivWithinAt (fun t => ∫ s in (0 : ℝ)..t, q s) (q x) (Icc 0 R) x := by
  let _ : Fact (x ∈ Icc 0 R) := ⟨hx⟩
  have hInt : IntervalIntegrable q volume 0 x := by
    apply (hq.mono ?_).intervalIntegrable
    intro y hy
    rw [Set.uIcc_of_le hx.1] at hy
    exact ⟨hy.1, le_trans hy.2 hx.2⟩
  have hSM := hq.stronglyMeasurableAtFilter_nhdsWithin
    (μ := volume) measurableSet_Icc x
  exact intervalIntegral.integral_hasDerivWithinAt_right hInt
    (s := Icc 0 R) (t := Icc 0 R) hSM (hq x hx)

/-- Bounds `|φ_d'|, |φ_d''|, |φ_d'''| ≤ ‖φ_d‖_{C³}` on `[0,R]`. -/
lemma c3Norm_bounds {R : ℝ} {φd : ℝ → ℝ} (hR : 0 < R) (hφd : ContDiffOn ℝ 3 φd (Icc 0 R)) :
    ∀ s ∈ Icc 0 R,
      |derivWithin φd (Icc 0 R) s| ≤ c3Norm R φd ∧
      |derivWithin (derivWithin φd (Icc 0 R)) (Icc 0 R) s| ≤ c3Norm R φd ∧
      |derivWithin (derivWithin (derivWithin φd (Icc 0 R)) (Icc 0 R)) (Icc 0 R) s| ≤
        c3Norm R φd := by
  have hU : UniqueDiffOn ℝ (Icc 0 R) := uniqueDiffOn_Icc hR
  have hd : ContDiffOn ℝ 2 (derivWithin φd (Icc 0 R)) (Icc 0 R) := hφd.derivWithin hU (by norm_num)
  have hd1 : ContDiffOn ℝ 1 (derivWithin (derivWithin φd (Icc 0 R)) (Icc 0 R)) (Icc 0 R) :=
    hd.derivWithin hU (by norm_num)
  have hc0 : ContinuousOn φd (Icc 0 R) := hφd.continuousOn
  have hc1 : ContinuousOn (derivWithin φd (Icc 0 R)) (Icc 0 R) := hd.continuousOn
  have hc2 : ContinuousOn (derivWithin (derivWithin φd (Icc 0 R)) (Icc 0 R)) (Icc 0 R) :=
    hd1.continuousOn
  have hc3 : ContinuousOn
      (derivWithin (derivWithin (derivWithin φd (Icc 0 R)) (Icc 0 R)) (Icc 0 R)) (Icc 0 R) :=
    hd1.continuousOn_derivWithin hU le_rfl
  have hbdd : BddAbove ((fun s => max (max |φd s| |derivWithin φd (Icc 0 R) s|)
      (max |derivWithin (derivWithin φd (Icc 0 R)) (Icc 0 R) s|
        |derivWithin (derivWithin (derivWithin φd (Icc 0 R)) (Icc 0 R)) (Icc 0 R) s|)) ''
      Icc 0 R) :=
    isCompact_Icc.bddAbove_image (ContinuousOn.sup (ContinuousOn.sup hc0.abs hc1.abs) (ContinuousOn.sup hc2.abs hc3.abs))
  intro s hs
  have hle := le_csSup hbdd (mem_image_of_mem _ hs)
  simp only [c3Norm]
  refine ⟨?_, ?_, ?_⟩ <;> refine le_trans ?_ hle
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

end CriticalCollapse.PsiP199
