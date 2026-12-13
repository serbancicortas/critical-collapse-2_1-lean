module

public import CriticalCollapse.Proofs.Mgv242.Jacobian
public import CriticalCollapse.Proofs.Mgv242.VolumeMain

@[expose] public section
namespace CriticalCollapse.Mgv242
open Set Filter Topology Mgd230 MeasureTheory

/-- Graph node MG-VOL (WCC2 l.1015-1033). In the
MG-CENTRE-REDUCTION setting of MG-SHRINK-1 (`D` maximal, `Λ < 0`, `ρ₀ ∈ (0,R]`,
`𝔪(φ_d,ρ₀) < 1`, `u* = a`, `δ := 1 - 𝔪(φ_d,ρ₀)`; `Λ < 0` is the MASS-GAP standing setting),
for `u₀ ∈ [0,u*)` with (S1) `r_*(u₀) ≤ δ³/(2000(1+|Λ|))`, `r_* = r(u₀,u*)`, and the generators
`χ_{u₀,r₀}` of `𝒟(u₀)` (MG-DOMAIN, times normalized by `u_B`), with the volume form
`𝐯(s,r₀) := d/dr₀ r(χ_{u₀,r₀}(s))`:
(i) `𝐯(u₀) = 1` and `d𝐯/ds = -(1/2)(∂_r γ̄)(χ(s)) 𝐯` along every generator;
(ii) `|𝐯 - 1| ≤ 4|Λ|r_*²/δ ≤ 10⁻⁶`;
(iii) `dVol = du dr = 𝐯 ds dr₀`: for every `r₁ ∈ (0,r_*]`, `u₀ < u₁ < u*` with `u₁` at most the
label of `χ_{u₀,r₁}` and every `E` continuous on the truncated domain `𝒟_{u₁,r₁}`,
`∫₀^{r₁}∫_{u₀}^{min(u_Γ(r̃),u₁)} E(χ_{u₀,r̃}(u)) 𝐯 du dr̃ = ∫_{u₀}^{u₁}∫₀^{r(χ_{u₀,r₁}(u))} E(u,r) dr du`.
The auxiliary clauses identify the total functions `generatorRadius` (`= r∘χ`) and
`generatorEndTime` (`= u_Γ`) used in the integrals with the indexed MG-DOMAIN carriers. -/
theorem mgVol {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ R φd D Ω r φ) (hΛ : Λ < 0)
    {ρ₀ : ℝ} (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    {a vp : ℝ}
    (haFirst : IsLeast {u | ∃ v, (u,v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2*ρ₀}} a)
    (hvFirst : IsLeast {v | (a,v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2*ρ₀}} vp)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a)
    {δ : ℝ} (hδ : δ = 1 - Elem.dataMass Λ R φd ρ₀)
    (hS1 : r (u₀,a) ≤ δ ^ 3 / (2000 * (1 + |Λ|))) :
    let hd := hmax.1
    let hcentre := Fs224.mgCentreReduction hmax hΛ hρ hm haFirst hvFirst
    let hDp : Mg155.deltaP a ⊆ D := fun _ hq => (hcentre.2.2.2.1 hq).1
    let hv : ∀ q ∈ Mg155.deltaP a, 0 < partialV D r q := fun q hq =>
      ((Mg155.mgReg_regularRegion hΛ hd hρ hm).2.2 q
        (hcentre.2.2.2.1 hq).1 (hcentre.2.2.2.1 hq).2).1
    (∀ r₀ (hr : r₀ ∈ Icc 0 (r (u₀,a))),
      generatorEndTime D r u₀ a r₀ = Mg155.uB D r (generatorV hd hDp hv hu r₀ hr) ∧
      (∀ s (hs : s ∈ generatorTimes hd hDp hv hu r₀ hr),
        generatorRadius hd hDp hv hu s r₀ = (chi hd hDp hv hu r₀ hr s hs).2) ∧
      volumeForm hd hDp hv hu (Mg155.uB D r u₀) r₀ = 1 ∧
      ∀ s (hs : s ∈ generatorTimes hd hDp hv hu r₀ hr),
        HasDerivWithinAt (fun s' => volumeForm hd hDp hv hu s' r₀)
          (-(1 / 2) * partialV (Cont180.bondiImage D r a) (Cont180.bondiGamBar D r a)
              (chi hd hDp hv hu r₀ hr s hs) * volumeForm hd hDp hv hu s r₀)
          (generatorTimes hd hDp hv hu r₀ hr) s ∧
        |volumeForm hd hDp hv hu s r₀ - 1| ≤ 4 * |Λ| * r (u₀,a) ^ 2 / δ) ∧
    4 * |Λ| * r (u₀,a) ^ 2 / δ ≤ 1 / 1000000 ∧
    (∀ r₁ (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a))) (u₁ : ℝ), u₀ < u₁ → u₁ < a →
      u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le, hr₁.2⟩ →
      ∀ E : ℝ × ℝ → ℝ,
        ContinuousOn E (truncatedDomain D r u₀ u₁
          (generatorV hd hDp hv hu r₁ ⟨hr₁.1.le, hr₁.2⟩)) →
        ∫ x in (0 : ℝ)..r₁, ∫ s in (Mg155.uB D r u₀)..(min (generatorEndTime D r u₀ a x)
            (Mg155.uB D r u₁)),
            E (s, generatorRadius hd hDp hv hu s x) * volumeForm hd hDp hv hu s x =
          ∫ s in (Mg155.uB D r u₀)..(Mg155.uB D r u₁),
            ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, E (s, y)) := by
  intro hd hcentre hDp hv
  have hjac := mgVol_jacobian hmax hΛ hρ hm haFirst hvFirst hu hδ hS1
  refine ⟨fun r₀ hr => ⟨?_, fun s hs => generatorRadius_chi hd hΛ hDp hv hu hr hs,
    (hjac.1 r₀ hr).1, (hjac.1 r₀ hr).2⟩, hjac.2, ?_⟩
  · unfold generatorEndTime
    rw [generatorV_eq_sliceInverse hd hDp hv hu hr]
  · intro r₁ hr₁ u₁ h01 h1a h1v E hE
    rw [generatorV_eq_sliceInverse hd hDp hv hu ⟨hr₁.1.le, hr₁.2⟩] at h1v hE
    exact dVol_iterated hd hΛ hDp hv hu hr₁ h01.le h1a h1v hE

end CriticalCollapse.Mgv242
