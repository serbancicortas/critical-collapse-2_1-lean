module

public import CriticalCollapse.Proofs.Mgi257.Iterated

@[expose] public section
namespace CriticalCollapse.Mgi257
open Set Filter Topology Mgd230 Mgv242 MeasureTheory
open scoped ENNReal

/-- Graph node MG-VOL#iterated (MASS-GAP L335; WCC2 L1028–1033), with no
shrinking hypothesis (S1): identification of the generator radius and end time
with the MG-DOMAIN carriers, positivity of the volume Jacobian, and the iterated
volume identity for every nonnegative integrand measurable on the truncation.
The local measurability premise uses the induced measurable space on the subtype
via `domRestrict`; the integrand may be arbitrary outside the truncated domain.
Both integrals take values in `[0,∞]`, without a finiteness premise. -/
theorem mgVolIteratedOn {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ R φd D Ω r φ) (hΛ : Λ < 0)
    {ρ₀ : ℝ} (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    {a vp : ℝ}
    (haFirst : IsLeast {u | ∃ v, (u,v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2*ρ₀}} a)
    (hvFirst : IsLeast {v | (a,v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2*ρ₀}} vp)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a)
    {δ : ℝ} (hδ : δ = 1 - Elem.dataMass Λ R φd ρ₀) :
    let hd := hmax.1
    let hcentre := Fs224.mgCentreReduction hmax hΛ hρ hm haFirst hvFirst
    let hDp : Mg155.deltaP a ⊆ D := fun _ hq => (hcentre.2.2.2.1 hq).1
    let hv : ∀ q ∈ Mg155.deltaP a, 0 < partialV D r q := fun q hq =>
      ((Mg155.mgReg_regularRegion hΛ hd hρ hm).2.2 q
        (hcentre.2.2.2.1 hq).1 (hcentre.2.2.2.1 hq).2).1
    (∀ r₀ (hr : r₀ ∈ Icc 0 (r (u₀,a))),
      generatorEndTime D r u₀ a r₀ = Mg155.uB D r (generatorV hd hDp hv hu r₀ hr) ∧
      ∀ s (hs : s ∈ generatorTimes hd hDp hv hu r₀ hr),
        generatorRadius hd hDp hv hu s r₀ = (chi hd hDp hv hu r₀ hr s hs).2 ∧
        0 < volumeForm hd hDp hv hu s r₀) ∧
    (∀ r₁ (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a))) (u₁ : ℝ), u₀ ≤ u₁ → u₁ < a →
      u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le, hr₁.2⟩ →
      ∀ E : ℝ × ℝ → ℝ≥0∞,
      Measurable ((truncatedDomain D r u₀ u₁ (sliceInverse r u₀ a r₁)).domRestrict E) →
        ∫⁻ x in Ioc (0 : ℝ) r₁, ∫⁻ s in Ioc (Mg155.uB D r u₀)
            (min (generatorEndTime D r u₀ a x) (Mg155.uB D r u₁)),
            E (s, generatorRadius hd hDp hv hu s x) *
              ENNReal.ofReal (volumeForm hd hDp hv hu s x) =
          ∫⁻ s in Ioc (Mg155.uB D r u₀) (Mg155.uB D r u₁),
            ∫⁻ y in Ioc (0 : ℝ) (generatorRadius hd hDp hv hu s r₁), E (s, y)) := by
  intro hd hcentre hDp hv
  refine ⟨?_, ?_⟩
  · exact (Mgv242.mgVolIterated hmax hΛ hρ hm haFirst hvFirst hu hδ).1
  · intro r₁ hr₁ u₁ h01 h1a h1v E hE
    rw [generatorV_eq_sliceInverse hd hDp hv hu ⟨hr₁.1.le, hr₁.2⟩] at h1v
    exact dVol_lintegralOn hd hΛ hDp hv hu hr₁ h01 h1a h1v hE

end CriticalCollapse.Mgi257
