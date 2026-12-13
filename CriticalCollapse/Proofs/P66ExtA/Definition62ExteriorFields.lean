module

public import CriticalCollapse.Proofs.P66ExtA.Definition62Identification
public import CriticalCollapse.Proofs.P66ExtA.NativeExteriorCoverage
public import CriticalCollapse.Proofs.P66ExtA.IdentifiedRectangleSize

@[expose] public section

namespace CriticalCollapse.P66ExtA

open Set B0 B0x287 DoubleNull Elem GammaCe Geom LocRi191

set_option autoImplicit false

/-- Definition 6.2 and Proposition 6.6, TeX L.2368–2383 and L.2787–2808.
Identification of the native backward developments identifies their
natural-width exterior domains and all three pulled-back fields,
including the squared lapse with the within-interval Jacobian. -/
theorem exteriorDefinition62_pullback_agreement
    {a b X W Λ : ℝ} {c : ℝ → ℝ} {H : ℝ → ℝ}
    {Ω₁ r₁ φ₁ Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a b X) (dataM a b X) centerLine c Ω₁ r₁ φ₁)
    (actual : BackwardDevelopment 3 Λ (kM a b X) (dataM a b X) centerLine c Ω₂ r₂ φ₂)
    (hDomain : actual.domain = d.domain)
    (hΩ : EqOn actual.lapse d.lapse d.domain)
    (hr : EqOn actual.radius d.radius d.domain)
    (hφ : EqOn actual.scalar d.scalar d.domain)
    (hExterior : outgoingChartDomain (Icc a b) (Icc 0 W) H d.domain =
      exteriorRectangle a b W) :
    let Q := exteriorRectangle a b W
    outgoingChartDomain (Icc a b) (Icc 0 W) H actual.domain = Q ∧
    EqOn (outgoingChartLapse (Icc 0 W) H d.lapse)
      (outgoingChartLapse (Icc 0 W) H actual.lapse) Q ∧
    EqOn (outgoingChartField H d.radius) (outgoingChartField H actual.radius) Q ∧
    EqOn (outgoingChartField H d.scalar) (outgoingChartField H actual.scalar) Q := by
  intro Q
  have hMap (p : ℝ × ℝ) (hp : p ∈ Q) : (p.1, H p.2) ∈ d.domain := by
    have h : p ∈ outgoingChartDomain (Icc a b) (Icc 0 W) H d.domain :=
      hExterior.symm ▸ (show p ∈ exteriorRectangle a b W from hp)
    exact h.2
  exact ⟨hDomain.symm ▸ hExterior,
    fun p hp => by simp only [outgoingChartLapse, hΩ (hMap p hp)],
    fun p hp => by simp only [outgoingChartField, hr (hMap p hp)],
    fun p hp => by simp only [outgoingChartField, hφ (hMap p hp)]⟩

/-- Definitions 6.1–6.2. The exterior lower bound for the background
radius slope supplies the terminal sign in the centre-normalized
uniqueness argument. -/
theorem exteriorDefinition62_of_background_slope
    {n : ℕ} {a b V₀ Λ eps : ℝ} (hΛ : Λ < 0)
    (hab : a < b) (hb : b < 0) (hV₀ : 0 < V₀)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hBg : IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ)
    (hSlope : 0 < partialV (regionExt a V₀) r (b,V₀))
    {K Ki J c : ℝ → ℝ} (hbK : b < K V₀)
    (hK : IsIncrDiffeoOn 4 K Ki (Icc (b0VGamma n b) V₀) (Icc b (K V₀)))
    (hJ : HasDerivAt K (J V₀) V₀) (hJpos : 0 < J V₀)
    {Ω₁ r₁ φ₁ : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a b (K V₀)) (dataM a b (K V₀)) centerLine c Ω₁ r₁ φ₁)
    (hDomain : d.domain = kM a b (K V₀))
    (hTrace : ∀ v ∈ Icc (b0VGamma n b) V₀,
      d.radius (b,K v) = r (b,v) ∧ d.scalar (b,K v) = (1-eps)*φ (b,v)) :
    ∀ (Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ)
      (actual : BackwardDevelopment 3 Λ (kM a b (K V₀)) (dataM a b (K V₀))
        centerLine c Ω₂ r₂ φ₂),
    IsMaximalBackwardDevelopment actual →
    (∀ v ∈ Icc (b0VGamma n b) V₀,
      actual.radius (b,K v) = r (b,v) ∧ actual.scalar (b,K v) = (1-eps)*φ (b,v)) →
    actual.domain = d.domain ∧ EqOn actual.lapse d.lapse d.domain ∧
      EqOn actual.radius d.radius d.domain ∧ EqOn actual.scalar d.scalar d.domain := by
  have hL : b0VGamma n b < V₀ := (b0Vchart_neg hb).trans hV₀
  have hCone : MapsTo (fun v => (b,v)) (Icc (b0VGamma n b) V₀) (b0P n a V₀) :=
    fun _ hv => ⟨hab.le,hb,hv.1,hv.2⟩
  have hP : (b,V₀) ∈ regionExt a V₀ := ⟨hab.le,hb,hV₀.le,le_rfl⟩
  have hSub : regionExt a V₀ ⊆ b0P n a V₀ := fun p hp =>
    ⟨hp.1,hp.2.1,(b0Vchart_neg hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  have hDiff := hBg.2.2.2.1.differentiableOn (by norm_num) (b,V₀) (hSub hP)
  have hSlope' : 0 < partialV (b0P n a V₀) r (b,V₀) := by
    rw [← Model2.partialV_subset hSub (CovRootA.uniqueDiffOn_regionExt hV₀) hP hDiff]
    exact hSlope
  exact exteriorDefinition62_identification_in_prescribedChart hΛ hL hbK hK hJ hJpos
    (GammaCe.trace_hasDerivWithinAt (fun _ hv => hCone hv) hDiff) hSlope' d hDomain hTrace

end CriticalCollapse.P66ExtA
