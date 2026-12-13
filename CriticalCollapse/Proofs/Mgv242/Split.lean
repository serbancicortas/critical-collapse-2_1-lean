module

public import CriticalCollapse.Proofs.Mgv242.SplitIter

@[expose] public section
namespace CriticalCollapse.Mgv242
open Set Filter Topology Mgd230 MeasureTheory
open scoped ENNReal

/-- Graph node MG-VOL, flow part, without the shrinking hypothesis (S1) (
@L332-L335; WCC2 l.1015-1022). In the MG-CENTRE-REDUCTION setting (`D` maximal, `Λ < 0`,
`ρ₀ ∈ (0,R]`, `𝔪(φ_d,ρ₀) < 1`, `u* = a`, `δ := 1 - 𝔪(φ_d,ρ₀)`), for every `u₀ ∈ [0,u*)` and every
generator `χ_{u₀,r₀}` (`r₀ ∈ [0,r_*]`) of `𝒟(u₀)`, the volume form
`𝐯 = d/dr₀ r(χ_{u₀,r₀}(s))` satisfies `𝐯(u₀) = 1` and `d𝐯/ds = -(1/2)(∂_rγ̄)(χ(s)) 𝐯` within the
parameter interval of the generator (times normalized by `u_B`). No `(S1)`. -/
theorem mgVolFlow {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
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
    ∀ r₀ (hr : r₀ ∈ Icc 0 (r (u₀,a))),
      volumeForm hd hDp hv hu (Mg155.uB D r u₀) r₀ = 1 ∧
      ∀ s (hs : s ∈ generatorTimes hd hDp hv hu r₀ hr),
        HasDerivWithinAt (fun s' => volumeForm hd hDp hv hu s' r₀)
          (-(1 / 2) * partialV (Cont180.bondiImage D r a) (Cont180.bondiGamBar D r a)
              (chi hd hDp hv hu r₀ hr s hs) * volumeForm hd hDp hv hu s r₀)
          (generatorTimes hd hDp hv hu r₀ hr) s := by
  intro hd hcentre hDp hv r₀ hr
  refine ⟨?_, fun s hs => volumeForm_hasDeriv hd hΛ hDp hv hu hr hs⟩
  have h0 : r (u₀,u₀) = 0 :=
    (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨le_rfl, hu.2.le⟩)).2.mpr rfl
  have hx : r₀ ∈ Icc (r (u₀,u₀)) (r (u₀,a)) := by rw [h0]; exact hr
  have hV := generatorV_spec hd hDp hv hu hr
  rw [volumeForm_eq hd hΛ hDp hv hu ⟨le_rfl, hu.2⟩ hx,
    ← generatorV_eq_sliceInverse hd hDp hv hu hr]
  exact div_self (hv _ (Mg155.mem_deltaP_iff.mpr ⟨hu.1, hV.1.1, hV.1.2, hu.2⟩)).ne'

/-- Graph node MG-VOL, iterated volume identity, without `(S1)` and for arbitrary measurable
`E ≥ 0` (MASS-GAP L335; WCC2 l.1028-1033), in the setting of `mgVolFlow`. For every
`r₁ ∈ (0,r_*]` and `u₀ ≤ u₁ < u*` with `u₁` at most the label of `χ_{u₀,r₁}`, and every measurable
`E : ℝ × ℝ → [0,∞]`, with Lebesgue integrals valued in `[0,∞]` (so that no integrability
hypothesis is needed; signed integrands follow by splitting):
`∫⁻_{(0,r₁]}∫⁻_{(u₀,min(u_Γ(r̃),u₁)]} E(χ_{u₀,r̃}(u)) 𝐯 du dr̃ = ∫⁻_{(u₀,u₁]}∫⁻_{(0,r(χ_{u₀,r₁}(u))]} E dr du`.
The auxiliary clauses identify `generatorRadius`/`generatorEndTime` with the indexed carriers and
state `𝐯 > 0` (so `ENNReal.ofReal 𝐯` is `𝐯`). -/
theorem mgVolIterated {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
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
      ∀ E : ℝ × ℝ → ℝ≥0∞, Measurable E →
        ∫⁻ x in Ioc (0 : ℝ) r₁, ∫⁻ s in Ioc (Mg155.uB D r u₀)
            (min (generatorEndTime D r u₀ a x) (Mg155.uB D r u₁)),
            E (s, generatorRadius hd hDp hv hu s x) *
              ENNReal.ofReal (volumeForm hd hDp hv hu s x) =
          ∫⁻ s in Ioc (Mg155.uB D r u₀) (Mg155.uB D r u₁),
            ∫⁻ y in Ioc (0 : ℝ) (generatorRadius hd hDp hv hu s r₁), E (s, y)) := by
  intro hd hcentre hDp hv
  refine ⟨fun r₀ hr => ⟨?_, fun s hs => ⟨generatorRadius_chi hd hΛ hDp hv hu hr hs, ?_⟩⟩, ?_⟩
  · unfold generatorEndTime
    rw [generatorV_eq_sliceInverse hd hDp hv hu hr]
  · obtain ⟨t, ht, rfl⟩ := hs
    obtain ⟨htI, -, hxr⟩ := time_le_label hd hΛ hDp hv hu hr ht
    exact volumeForm_pos_at hd hΛ hDp hv hu htI hxr
  · intro r₁ hr₁ u₁ h01 h1a h1v E hE
    rw [generatorV_eq_sliceInverse hd hDp hv hu ⟨hr₁.1.le, hr₁.2⟩] at h1v
    exact dVol_lintegral hd hΛ hDp hv hu hr₁ h01 h1a h1v hE

end CriticalCollapse.Mgv242
