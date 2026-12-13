module

public import CriticalCollapse.Proofs.Mgd230.Main
public import CriticalCollapse.Proofs.MassGap194.Geom

@[expose] public section
namespace CriticalCollapse.Mgv242
open Set Filter Topology Mgd230

section
variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} (hd : IsDevelopment k Λ R φd D Ω r φ)
  {a : ℝ} (hDp : Mg155.deltaP a ⊆ D)
  (hv : ∀ q ∈ Mg155.deltaP a, 0 < partialV D r q)
  {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a)

/-- WCC2 l.1015-1020 (MASS-GAP L332-335): the initial radii `r₀` of the generators
`χ_{u₀,r₀}` that are still defined at the normalized time `s`. -/
def generatorRadii (s : ℝ) : Set ℝ :=
  {r₀ | ∃ hr : r₀ ∈ Icc 0 (r (u₀,a)), s ∈ generatorTimes hd hDp hv hu r₀ hr}

open scoped Classical in
/-- WCC2 l.1015-1020: the radius `r(χ_{u₀,r₀}(s))` of the generator `χ_{u₀,r₀}` at the
normalized time `s`; the value `0` outside the domain where the indexed generator is defined
is never used (all derivatives below are taken within `generatorRadii`). -/
noncomputable def generatorRadius (s r₀ : ℝ) : ℝ :=
  if hr : r₀ ∈ Icc 0 (r (u₀,a)) then
    if hs : s ∈ generatorTimes hd hDp hv hu r₀ hr then
      (chi hd hDp hv hu r₀ hr s hs).2 else 0
  else 0

/-- WCC2 l.1015-1020 (volume form definition, MASS-GAP L332-335):
`𝐯(u₀,r₀,s) := d/dr₀ r(χ_{u₀,r₀}(s))`, the derivative taken within the set of
initial radii for which the generator is defined at the time `s`. -/
noncomputable def volumeForm (s r₀ : ℝ) : ℝ :=
  derivWithin (generatorRadius hd hDp hv hu s) (generatorRadii hd hDp hv hu s) r₀

/-- The inverse of the initial radial slice `v ↦ r(u₀,v)` on `[u₀,a]` (representative of
the label `generatorV`; used only inside proofs). -/
noncomputable def sliceInverse (r : ℝ × ℝ → ℝ) (u₀ a x : ℝ) : ℝ :=
  Function.invFunOn (fun v => r (u₀,v)) (Icc u₀ a) x

include hd hDp hv hu

lemma sliceInverse_spec {x : ℝ} (hx : x ∈ Icc 0 (r (u₀,a))) :
    sliceInverse r u₀ a x ∈ Icc u₀ a ∧ r (u₀,sliceInverse r u₀ a x) = x := by
  have hex : ∃ v ∈ Icc u₀ a, r (u₀,v) = x := by
    have := radius_slice_image hd hDp hv hu ▸ hx
    exact this
  exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩

lemma generatorV_eq_sliceInverse {r₀ : ℝ} (hr : r₀ ∈ Icc 0 (r (u₀,a))) :
    generatorV hd hDp hv hu r₀ hr = sliceInverse r u₀ a r₀ := by
  have h1 := generatorV_spec hd hDp hv hu hr
  have h2 := sliceInverse_spec hd hDp hv hu hr
  exact (radius_slice_strictMono hd hDp hv hu).injOn h1.1 h2.1 (h1.2.trans h2.2.symm)

end
end CriticalCollapse.Mgv242
