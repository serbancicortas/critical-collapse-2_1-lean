module

public import CriticalCollapse.Proofs.BnChainA.ExteriorSeamTrace
public import CriticalCollapse.Proofs.RrChainD.GSourceChart
public import CriticalCollapse.Proofs.Rrx294.StripPointwise

@[expose] public section
namespace CriticalCollapse.BnChainA

open Set BnChainB DoubleNull GammaCe NCData RrChainC RrChainD Rrx294

/-- The actual attained second strip reads the mixed solution's zero-seam
trace in the composite integral chart ( L.49–59).
The derivative of the inverse integral supplies the lapse factor on the
closed interval, including its zero endpoint. -/
theorem bnasm_attained_integral_seam {t eps Λ v V V₀ q uIn : ℝ}
    (hV : V < 0) (hV₀ : 0 ≤ V₀)
    {D : NonCollapsingInteriorData t eps Λ}
    (E : NonCollapsingExteriorData D v V V₀)
    {K J : ℝ → ℝ} (hK : ∀ x, HasDerivAt K (J x) x)
    (Ω r φ : ℝ × ℝ → ℝ) :
    let I := Icc V 0
    let w := tildeV eps q |t| (fun x => E.OmegaSq (t,x)/partialV E.domain E.radius (t,x))
    let lo := w V
    let F := Function.invFunOn w I
    let χ := K ∘ F
    let Ωs := fun p : ℝ × ℝ => Ω (p.1,K (F p.2)) *
      derivWithin K I (F p.2) * Real.exp (-coneLogJacobian E q (F p.2))
    let rs := fun p : ℝ × ℝ => r (p.1,K (F p.2))
    let φs := fun p : ℝ × ℝ => φ (p.1,K (F p.2))
    IsDoubleNullSolution 3 Λ (strip2 uIn t lo) Ωs rs φs →
    ∀ u ∈ Icc uIn t,
      0 < Ωs (u,0) ∧
      Ωs (u,0) = paperChartLapse (Icc lo 0) χ Ω (u,0) ∧
      rs (u,0) = paperChartField χ r (u,0) ∧
      φs (u,0) = paperChartField χ φ (u,0) := by
  intro I w lo F χ Ωs rs φs hSol u hu
  have hw := strip2G_actualChartC4 (a := q) E hV hV₀
  have hwZero : w 0 = 0 := by simp [w,tildeV]
  have hlo : lo < 0 := by
    have h := hw.strictMonoOn (show V ∈ Icc V 0 from ⟨le_rfl,hV.le⟩)
      (show (0 : ℝ) ∈ Icc V 0 from ⟨hV.le,le_rfl⟩) hV
    change lo < w 0 at h
    rwa [hwZero] at h
  have hz : (0 : ℝ) ∈ Icc lo 0 := ⟨hlo.le,le_rfl⟩
  have hF := strip2G_actualInverseDerivative (a := q) (y := 0) E hV hV₀ hz
  have hDerK := (hK (F 0)).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hV (F 0) (hw.mapsTo_inv hz))
  have hDerχ := ((hK (F 0)).comp_hasDerivWithinAt 0
    (hw.symm.hasDerivWithinAt (by norm_num) hz)).derivWithin (hw.uniqueDiffOn' _ hz)
  change derivWithin χ (Icc lo 0) 0 = J (F 0) * derivWithin F (Icc lo 0) 0 at hDerχ
  have hp : (u,0) ∈ strip2 uIn t lo := ⟨hu.1,hu.2,hlo.le,le_rfl⟩
  refine ⟨hSol.2.2.2.2.2.1 _ hp,?_,rfl,rfl⟩
  change Ω (u,K (F 0)) * derivWithin K I (F 0) * _ =
    Ω (u,K (F 0)) * derivWithin χ (Icc lo 0) 0
  change derivWithin F (Icc lo 0) 0 = Real.exp (-coneLogJacobian E q (F 0)) at hF
  rw [hDerχ,hDerK,hF,mul_assoc]

end CriticalCollapse.BnChainA

