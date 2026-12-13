module

public import CriticalCollapse.Proofs.Mgd230.Analysis
public import CriticalCollapse.Proofs.Cont180.BondiTransport

@[expose] public section
namespace CriticalCollapse.Mgd230
open Set

/-- MASS-GAP L266, L303–308: the punctured double-null triangle
`𝒟(u₀) = Δ(u₀,a) \ {(a,a)}`. -/
def nullDomain (u₀ a : ℝ) : Set (ℝ × ℝ) :=
  {q | u₀ ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ a ∧ q.1 < a}

/-- MASS-GAP L273–275, L307: inverse of normalized time, defined only on
its image of `[0,a]`. The supplied image witness provides the inverse value;
no value is assigned outside that image. -/
noncomputable def timeInverse (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) (a u : ℝ)
    (hu : u ∈ Mg155.uB D r '' Icc 0 a) : ℝ :=
  Classical.choose hu

/-- Graph node MG-DOMAIN (MASS-GAP L307): the indexed inverse belongs to
its source interval and maps to its supplied normalized time. -/
lemma timeInverse_spec {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ} {a u : ℝ}
    (hu : u ∈ Mg155.uB D r '' Icc 0 a) :
    timeInverse D r a u hu ∈ Icc 0 a ∧
      Mg155.uB D r (timeInverse D r a u hu) = u :=
  Classical.choose_spec hu

/-- MASS-GAP L307: `R(u) = r(u,u*)`, defined only for normalized times
in the image of `[0,a)`, with the first coordinate converted to double-null time. -/
noncomputable def outerRadius (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) (a u : ℝ)
    (hu : u ∈ Mg155.uB D r '' Ico 0 a) : ℝ :=
  r (timeInverse D r a u (image_mono Ico_subset_Icc_self hu),a)

/-- MASS-GAP L266 and L307; WCC2 L894–896: `𝒟(u₀)` expressed in Bondi coordinates. -/
noncomputable def bondiDomain (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) (u₀ a : ℝ) :
    Set (ℝ × ℝ) := Cont180.chartMap (Mg155.uB D r) r '' nullDomain u₀ a

section
variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} (hd : IsDevelopment k Λ R φd D Ω r φ)
  {a : ℝ} (hDp : Mg155.deltaP a ⊆ D)
  (hv : ∀ q ∈ Mg155.deltaP a, 0 < partialV D r q)
  {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a)

include hd hDp hu in
/-- Graph node MG-DOMAIN (MASS-GAP L303–306): the outer initial radius
belongs to the permitted closed radial interval. -/
lemma outerInitialRadius_mem : r (u₀,a) ∈ Icc 0 (r (u₀,a)) :=
  ⟨(hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨hu.2.le,le_rfl⟩)).1,le_rfl⟩

/-- MASS-GAP L304–306: the constant double-null `v` label of an incoming
generator. The radius proof restricts this inverse to the initial radial slice;
the slice-image theorem supplies an actual preimage. -/
noncomputable def generatorV (r₀ : ℝ) (hr : r₀ ∈ Icc 0 (r (u₀,a))) : ℝ :=
  Classical.choose (show r₀ ∈ (fun v => r (u₀,v)) '' Icc u₀ a by
    rw [radius_slice_image hd hDp hv hu]; exact hr)

/-- Graph node MG-DOMAIN (MASS-GAP L304): the indexed generator label
is on the initial outgoing slice and has the prescribed radius. -/
lemma generatorV_spec {r₀ : ℝ} (hr : r₀ ∈ Icc 0 (r (u₀,a))) :
    generatorV hd hDp hv hu r₀ hr ∈ Icc u₀ a ∧
      r (u₀,generatorV hd hDp hv hu r₀ hr) = r₀ :=
  Classical.choose_spec (show r₀ ∈ (fun v => r (u₀,v)) '' Icc u₀ a by
    rw [radius_slice_image hd hDp hv hu]; exact hr)

/-- MASS-GAP L305–306: the generator's valid normalized times. An interior
label includes its regular centre endpoint; the singular endpoint is excluded.
Only radii on the initial slice are accepted. -/
noncomputable def generatorTimes (r₀ : ℝ) (hr : r₀ ∈ Icc 0 (r (u₀,a))) : Set ℝ :=
  Mg155.uB D r '' (Icc u₀ (generatorV hd hDp hv hu r₀ hr) ∩ Iio a)

/-- Graph node MG-DOMAIN (MASS-GAP L304–306): generator parameters
are normalized times in the regular time range. -/
lemma generatorTimes_mem {r₀ s : ℝ} (hr : r₀ ∈ Icc 0 (r (u₀,a)))
    (hs : s ∈ generatorTimes hd hDp hv hu r₀ hr) :
    s ∈ Mg155.uB D r '' Ico 0 a := by
  obtain ⟨t,ht,he⟩ := hs
  exact ⟨t,⟨hu.1.trans ht.1.1,ht.2⟩,he⟩

/-- MASS-GAP L304–306; WCC2 L936–939: the incoming generator parametrized
by normalized Bondi time. Both its initial radius and its time are indexed by
proofs of membership in their source domains. -/
noncomputable def chi (r₀ : ℝ) (hr : r₀ ∈ Icc 0 (r (u₀,a))) (s : ℝ)
    (hs : s ∈ generatorTimes hd hDp hv hu r₀ hr) : ℝ × ℝ :=
  (s,r (timeInverse D r a s
    (image_mono Ico_subset_Icc_self (generatorTimes_mem hd hDp hv hu hr hs)),
    generatorV hd hDp hv hu r₀ hr))

end

/-- WCC2 L977–983: double-null description of the domain truncated at an
outgoing slice and at the incoming generator labelled by `v₁`. -/
def truncatedNullDomain (u₀ u₁ v₁ : ℝ) : Set (ℝ × ℝ) :=
  {q | u₀ ≤ q.1 ∧ q.1 ≤ u₁ ∧ q.1 ≤ q.2 ∧ q.2 ≤ v₁}

/-- WCC2 L977–983: the truncated domain transported to Bondi coordinates.
`u₁` here is the double-null time of its final outgoing slice. -/
noncomputable def truncatedDomain (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ)
    (u₀ u₁ v₁ : ℝ) : Set (ℝ × ℝ) :=
  Cont180.chartMap (Mg155.uB D r) r '' truncatedNullDomain u₀ u₁ v₁

end CriticalCollapse.Mgd230
