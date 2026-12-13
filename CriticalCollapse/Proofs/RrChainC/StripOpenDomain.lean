module

public import CriticalCollapse.Proofs.RrChainC.StripPastScalarRegularity
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set Rrx294

/-- Graph nodes STRIP2-Z0 and STRIP2-B (STRIP2-CLOSE §§2.3, 2.10): intersecting a relatively open development domain
with the closed strip preserves unique within-domain derivatives and
places every point in the closure of the interior. This is an ambient
solution domain, before choosing any compact bootstrap test set. -/
theorem strip2B_openStripGeometry {K D : Set (ℝ × ℝ)} {uIn uEnd VEnd : ℝ}
    (hu : uIn < uEnd) (hV : VEnd < 0)
    (hrel : ∃ O, IsOpen O ∧ D = O ∩ K)
    (hRK : strip2 uIn uEnd VEnd ⊆ K) :
    UniqueDiffOn ℝ (D ∩ strip2 uIn uEnd VEnd) ∧
      D ∩ strip2 uIn uEnd VEnd ⊆ closure (interior (D ∩ strip2 uIn uEnd VEnd)) := by
  obtain ⟨O,hO,rfl⟩ := hrel
  let R := strip2 uIn uEnd VEnd
  have heq : (O ∩ K) ∩ R = O ∩ R := by
    ext p
    exact ⟨fun hp => ⟨hp.1.1,hp.2⟩,fun hp => ⟨⟨hp.1,hRK hp.2⟩,hp.2⟩⟩
  have hR : R = Icc uIn uEnd ×ˢ Icc VEnd 0 := by
    ext p
    change (uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ VEnd ≤ p.2 ∧ p.2 ≤ 0) ↔
      (uIn ≤ p.1 ∧ p.1 ≤ uEnd) ∧ VEnd ≤ p.2 ∧ p.2 ≤ 0
    tauto
  have hdiff : UniqueDiffOn ℝ R := by
    rw [hR]
    exact (uniqueDiffOn_Icc hu).prod (uniqueDiffOn_Icc hV)
  have hcl : closure (interior R) = R := by
    rw [hR,interior_prod_eq,closure_prod_eq,closure_interior_Icc hu.ne,closure_interior_Icc hV.ne]
  change UniqueDiffOn ℝ ((O ∩ K) ∩ R) ∧ (O ∩ K) ∩ R ⊆ closure (interior ((O ∩ K) ∩ R))
  rw [heq]
  refine ⟨by rw [inter_comm]; exact hdiff.inter hO,?_⟩
  intro p hp
  have hh : p ∈ O ∩ closure (interior R) := ⟨hp.1,hcl.symm ▸ hp.2⟩
  have hi : O ∩ interior R = interior (O ∩ R) := by rw [interior_inter,hO.interior_eq]
  rw [← hi]
  exact hO.inter_closure hh

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.2, 2.10): the actual
solution restricts to its open-in-strip ambient domain with unchanged
frozen partials. The characteristic projections then supply scalar-error
regularity and continuous energy functionals on that domain. No compact
test set is used as a differentiability domain. -/
theorem strip2B_openStripSolution {k : ℕ} {Λ : ℝ} {K D : Set (ℝ × ℝ)}
    {uIn uEnd VEnd a d1 d2 : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hu : uIn < uEnd) (hEnd : uEnd < 0) (hV : VEnd < 0)
    (hrel : ∃ O, IsOpen O ∧ D = O ∩ K) (hRK : strip2 uIn uEnd VEnd ⊆ K)
    (hsol : IsDoubleNullSolution k Λ D Ω r φ)
    (hpast : ∀ p ∈ D ∩ strip2 uIn uEnd VEnd,
      Icc p.1 uEnd ×ˢ Icc VEnd p.2 ⊆ D ∩ strip2 uIn uEnd VEnd) :
    let S := D ∩ strip2 uIn uEnd VEnd
    let ψ := stripPsi uEnd VEnd φ
    let f := partialU S ψ
    let g := partialV S ψ
    IsDoubleNullSolution k Λ S Ω r φ ∧ S ⊆ closure (interior S) ∧
      ContDiffOn ℝ 2 ψ S ∧
      ContinuousOn (fun p =>
        ((∫ t in VEnd..p.2, g (p.1,t)^2) +
          (∫ s in p.1..uEnd, ∫ t in VEnd..p.2, |s|⁻¹ * g (s,t)^2)) / |p.1|^d1) S ∧
      ContinuousOn (fun p => (∫ s in p.1..uEnd, |s|^a*f (s,p.2)^2) / |p.1|^d2) S ∧
      ∀ j : ℝ × ℝ → ℝ, DifferentiableOn ℝ j D → ∀ p ∈ S,
        partialU S j p = partialU D j p ∧ partialV S j p = partialV D j p := by
  intro S ψ f g
  obtain ⟨hS,hcl⟩ := strip2B_openStripGeometry hu hV hrel hRK
  have hs := Model2.isDoubleNullSolution_mono hsol inter_subset_left hS
  have hφ : ContDiffOn ℝ 2 φ S := hs.2.2.2.2.1.of_le (by exact_mod_cast hsol.1)
  obtain ⟨hψ,h1,h2⟩ := strip2B_scalarPastRegularity (a := a) (d1 := d1) (d2 := d2)
    hEnd inter_subset_right hpast hS hφ
  refine ⟨hs,hcl,hψ,h1,h2,?_⟩
  intro j hj p hp
  exact ⟨Model2.partialU_subset inter_subset_left hS hp (hj p hp.1),
    Model2.partialV_subset inter_subset_left hS hp (hj p hp.1)⟩

end CriticalCollapse.RrChainC
