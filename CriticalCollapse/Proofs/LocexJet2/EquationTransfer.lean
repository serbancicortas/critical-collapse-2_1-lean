module

public import CriticalCollapse.Proofs.LocexJet2.CentreNeighbourhood
public import CriticalCollapse.Proofs.LocexJet2.DomainAssembly

@[expose] public section

namespace CriticalCollapse.LocexJet2

open Set Filter Topology Loc4 Loc4b LocexLean

/-- Graph node LOCEX-JET: positive-radius points
of an open half-domain are interior points in the ambient plane. -/
theorem locexJet_halfDomain_interior {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {p : ℝ × ℝ} (hp : p ∈ halfDomain U) (hρ : 0 < p.1) :
    p ∈ interior (halfDomain U) := by
  simpa only [halfDomain,interior_inter,interior_prod_eq,interior_Ici,
    interior_univ,hU.interior_eq] using (show p ∈ (Ioi 0 ×ˢ (univ : Set ℝ)) ∩ U from
      ⟨⟨hρ,mem_univ _⟩,hp.2⟩)

/-- Graph node LOCEX-JET: first derivatives
within two nested domains agree at every interior point of the smaller domain. -/
theorem locexJet_dirD_interior_subset {D K : Set (ℝ × ℝ)} (hsub : D ⊆ K)
    (e : ℝ × ℝ) (f : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ interior D) :
    dirD D e f p = dirD K e f p := by
  have hD := mem_interior_iff_mem_nhds.mp hp
  have hK := Filter.mem_of_superset hD hsub
  simp only [dirD,fderivWithin_of_mem_nhds hD,fderivWithin_of_mem_nhds hK]

/-- Graph node LOCEX-JET: second derivatives
within nested domains agree at interior points, with no global regularity assumption on K. -/
theorem locexJet_two_interior_subset {D K : Set (ℝ × ℝ)} (hsub : D ⊆ K)
    (e v : ℝ × ℝ) (f : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ interior D) :
    dirD D e (dirD D v f) p = dirD K e (dirD K v f) p := by
  have hD := mem_interior_iff_mem_nhds.mp hp
  have hK := Filter.mem_of_superset hD hsub
  have hn : ∀ᶠ q in 𝓝 p, q ∈ interior D := isOpen_interior.mem_nhds hp
  have he : dirD D v f =ᶠ[𝓝 p] dirD K v f :=
    hn.mono (fun _ hq => locexJet_dirD_interior_subset hsub v f hq)
  simp only [dirD,fderivWithin_of_mem_nhds hD,fderivWithin_of_mem_nhds hK]
  exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L e) he.fderiv_eq

/-- Graph node LOCEX-JET: differentiable fields
have the same first derivative on a smaller domain with unique derivatives. -/
theorem locexJet_dirD_subset {D K : Set (ℝ × ℝ)} (hsub : D ⊆ K)
    (hD : UniqueDiffOn ℝ D) (e : ℝ × ℝ) {f : ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f K) {p : ℝ × ℝ} (hp : p ∈ D) :
    dirD D e f p = dirD K e f p := by
  exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L e)
    (fderivWithin_subset hsub (hD p hp) (hf p (hsub hp)))

/-- Graph node LOCEX-JET: the radius wave transfers
from general K without regularity assumptions on fields not used in this equation. -/
theorem locexJet_centreDomain_radius_wave {K : Set (ℝ × ℝ)} {I : Set ℝ}
    {Λ : ℝ} {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : CentreJetEquations K I Λ r W φ F) :
    ∀ p ∈ (halfDomain (centreNeighbourhood K I)), 0 < p.1 →
    partialU (halfDomain (centreNeighbourhood K I)) (partialU (halfDomain (centreNeighbourhood K I)) r) p -
    partialV (halfDomain (centreNeighbourhood K I)) (partialV (halfDomain (centreNeighbourhood K I)) r) p = 2 * |Λ| * W p * r p := by
  let D := halfDomain (centreNeighbourhood K I)
  have hs : D ⊆ K := locexJet_centreNeighbourhood_subset K I
  have hi : ∀ p ∈ D, 0 < p.1 → p ∈ interior D :=
    fun _ hp hρ => locexJet_halfDomain_interior (locexJet_centreNeighbourhood_open K I) hp hρ
  intro p hp hρ
  have he := h.radius_wave p (hs hp) hρ
  simp only [partialU_eq_dirD,partialV_eq_dirD] at he ⊢
  rw [locexJet_two_interior_subset hs (1,0) (1,0) r (hi p hp hρ),
    locexJet_two_interior_subset hs (0,1) (0,1) r (hi p hp hρ)]
  exact he

/-- Graph node LOCEX-JET: the scalar wave transfers
from general K without regularity assumptions on fields not used in this equation. -/
theorem locexJet_centreDomain_scalar_wave {K : Set (ℝ × ℝ)} {I : Set ℝ}
    {Λ : ℝ} {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : CentreJetEquations K I Λ r W φ F) :
    ∀ p ∈ (halfDomain (centreNeighbourhood K I)), 0 < p.1 →
    r p*(partialU (halfDomain (centreNeighbourhood K I)) (partialU (halfDomain (centreNeighbourhood K I)) φ) p -
      partialV (halfDomain (centreNeighbourhood K I)) (partialV (halfDomain (centreNeighbourhood K I)) φ) p) +
    partialU (halfDomain (centreNeighbourhood K I)) r p*partialU (halfDomain (centreNeighbourhood K I)) φ p =
    partialV (halfDomain (centreNeighbourhood K I)) r p*partialV (halfDomain (centreNeighbourhood K I)) φ p := by
  let D := halfDomain (centreNeighbourhood K I)
  have hs : D ⊆ K := locexJet_centreNeighbourhood_subset K I
  have hi : ∀ p ∈ D, 0 < p.1 → p ∈ interior D :=
    fun _ hp hρ => locexJet_halfDomain_interior (locexJet_centreNeighbourhood_open K I) hp hρ
  intro p hp hρ
  have he := h.scalar_wave p (hs hp) hρ
  simp only [partialU_eq_dirD,partialV_eq_dirD] at he ⊢
  rw [locexJet_two_interior_subset hs (1,0) (1,0) φ (hi p hp hρ),
    locexJet_two_interior_subset hs (0,1) (0,1) φ (hi p hp hρ),
    locexJet_dirD_interior_subset hs (1,0) r (hi p hp hρ),
    locexJet_dirD_interior_subset hs (1,0) φ (hi p hp hρ),
    locexJet_dirD_interior_subset hs (0,1) r (hi p hp hρ),
    locexJet_dirD_interior_subset hs (0,1) φ (hi p hp hρ)]
  exact he

/-- Graph node LOCEX-JET: the lapse wave transfers
from general K without regularity assumptions on fields not used in this equation. -/
theorem locexJet_centreDomain_lapse_wave {K : Set (ℝ × ℝ)} {I : Set ℝ}
    {Λ : ℝ} {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : CentreJetEquations K I Λ r W φ F) :
    ∀ p ∈ (halfDomain (centreNeighbourhood K I)), 0 < p.1 →
    partialU (halfDomain (centreNeighbourhood K I)) (partialU (halfDomain (centreNeighbourhood K I)) (fun q => Real.log (W q))) p -
    partialV (halfDomain (centreNeighbourhood K I)) (partialV (halfDomain (centreNeighbourhood K I)) (fun q => Real.log (W q))) p =
    partialV (halfDomain (centreNeighbourhood K I)) φ p^2-partialU (halfDomain (centreNeighbourhood K I)) φ p^2+2 * |Λ| * W p := by
  let D := halfDomain (centreNeighbourhood K I)
  have hs : D ⊆ K := locexJet_centreNeighbourhood_subset K I
  have hi : ∀ p ∈ D, 0 < p.1 → p ∈ interior D :=
    fun _ hp hρ => locexJet_halfDomain_interior (locexJet_centreNeighbourhood_open K I) hp hρ
  intro p hp hρ
  have he := h.lapse_wave p (hs hp) hρ
  simp only [partialU_eq_dirD,partialV_eq_dirD] at he ⊢
  rw [locexJet_two_interior_subset hs (1,0) (1,0) (fun q => Real.log (W q)) (hi p hp hρ),
    locexJet_two_interior_subset hs (0,1) (0,1) (fun q => Real.log (W q)) (hi p hp hρ),
    locexJet_dirD_interior_subset hs (0,1) φ (hi p hp hρ),
    locexJet_dirD_interior_subset hs (1,0) φ (hi p hp hρ)]
  exact he


/-- Graph node LOCEX-JET: the source
solution equations and centre data transfer from an arbitrary K to the regular
centre neighbourhood. Only first-order regularity is used to transfer the data. -/
theorem locexJet_equations_on_centreDomain {K : Set (ℝ × ℝ)} {I : Set ℝ}
    (hK : ContainsCentreStrip K I) {Λ : ℝ} {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : CentreJetEquations K I Λ r W φ F)
    (hr : DifferentiableOn ℝ r K) (hW : DifferentiableOn ℝ W K)
    (hφ : DifferentiableOn ℝ φ K) :
    CentreJetEquations (halfDomain (centreNeighbourhood K I)) I Λ r W φ F := by
  let D := halfDomain (centreNeighbourhood K I)
  have hd : JetDomain D I := locexJet_centreDomain hK
  have hs : D ⊆ K := locexJet_centreNeighbourhood_subset K I
  have hi : ∀ p ∈ D, 0 < p.1 → p ∈ interior D :=
    fun _ hp hρ => locexJet_halfDomain_interior (locexJet_centreNeighbourhood_open K I) hp hρ
  refine ⟨fun p hp => h.lapse_positive p (hs hp),?_,?_,?_,?_⟩
  · intro p hp hρ
    have he := h.radius_wave p (hs hp) hρ
    simp only [partialU_eq_dirD,partialV_eq_dirD] at he ⊢
    rw [locexJet_two_interior_subset hs (1,0) (1,0) r (hi p hp hρ),
      locexJet_two_interior_subset hs (0,1) (0,1) r (hi p hp hρ)]
    exact he
  · intro p hp hρ
    have he := h.scalar_wave p (hs hp) hρ
    simp only [partialU_eq_dirD,partialV_eq_dirD] at he ⊢
    rw [locexJet_two_interior_subset hs (1,0) (1,0) φ (hi p hp hρ),
      locexJet_two_interior_subset hs (0,1) (0,1) φ (hi p hp hρ),
      locexJet_dirD_interior_subset hs (1,0) r (hi p hp hρ),
      locexJet_dirD_interior_subset hs (1,0) φ (hi p hp hρ),
      locexJet_dirD_interior_subset hs (0,1) r (hi p hp hρ),
      locexJet_dirD_interior_subset hs (0,1) φ (hi p hp hρ)]
    exact he
  · intro p hp hρ
    have he := h.lapse_wave p (hs hp) hρ
    simp only [partialU_eq_dirD,partialV_eq_dirD] at he ⊢
    rw [locexJet_two_interior_subset hs (1,0) (1,0) (fun q => Real.log (W q)) (hi p hp hρ),
      locexJet_two_interior_subset hs (0,1) (0,1) (fun q => Real.log (W q)) (hi p hp hρ),
      locexJet_dirD_interior_subset hs (0,1) φ (hi p hp hρ),
      locexJet_dirD_interior_subset hs (1,0) φ (hi p hp hρ)]
    exact he
  · intro t ht
    have hp := hd.centre_mem t ht
    have he := h.centre_data t ht
    simp only [partialU_eq_dirD] at he ⊢
    rw [locexJet_dirD_subset hs hd.unique_diff (1,0) hr hp,
      locexJet_dirD_subset hs hd.unique_diff (1,0) hW hp,
      locexJet_dirD_subset hs hd.unique_diff (1,0) hφ hp]
    exact he

end CriticalCollapse.LocexJet2
