module

public import CriticalCollapse.Proofs.CextO3.Geometry
public import CriticalCollapse.Proofs.CextO2.Persistence

@[expose] public section

namespace CriticalCollapse.CextO3

open Set CentreExt CextO CextO2

/-- Graph node GT-CT-PERS-L, actual model-chart GLUE step
: on the source old/far/near decomposition, the
truncated top-two size is bounded by six times the sum of the three
piece sizes. All derivative comparisons are within the actual chart domains. -/
theorem truncatedTopTwo_threePiece {Λ R a α ε τ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hα : 1/2 < α) (hτ : τ ∈ Ioo 0 a) (hε : 0 < ε) (hτ3 : 3*ε < τ) :
    truncatedTopTwo α τ Ω r φ ≤ 6 * (
      truncatedTopTwo α (τ-ε) Ω r φ +
      topTwo α (rhoTDomain (farBand ε τ))
        (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) +
      topTwo α (rhoTDomain (nearTriangle ε τ))
        (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ)) := by
  let A := rhoTDomain (centreTriangle 0 (τ-ε))
  let B := rhoTDomain (farBand ε τ)
  let C := rhoTDomain (nearTriangle ε τ)
  have hτe : 0 < τ-ε := by linarith
  have hτn : τ-3*ε < τ := by linarith
  have hA : IsClosed A := rhoTDomain_isClosed (centreTriangle_isClosed _ _)
  have hB : IsClosed B := rhoTDomain_isClosed (farBand_isClosed _ _)
  have hC : IsClosed C := rhoTDomain_isClosed (by
    dsimp [nearTriangle]; exact centreTriangle_isClosed _ _)
  have cA : Convex ℝ A := rhoTDomain_convex (convex_centreTriangle _ _)
  have cB : Convex ℝ B := rhoTDomain_convex (farBand_convex _ _)
  have cC : Convex ℝ C := rhoTDomain_convex (by
    dsimp [nearTriangle]; exact convex_centreTriangle _ _)
  have uA : UniqueDiffOn ℝ A := uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle hτe)
  have uB : UniqueDiffOn ℝ B := uniqueDiffOn_rhoTDomain (farBand_uniqueDiff hε hτ3)
  have uC : UniqueDiffOn ℝ C := uniqueDiffOn_rhoTDomain (by
    dsimp [nearTriangle]; exact uniqueDiffOn_centreTriangle hτn)
  have hcov : A ∪ B ∪ C = rhoTDomain (centreTriangle 0 τ) :=
    (rhoTDomain_threePieceCover hε.le hτ3.le).symm
  have cU : Convex ℝ (A ∪ B ∪ C) := by
    rw [hcov]; exact rhoTDomain_convex (convex_centreTriangle _ _)
  have uU : UniqueDiffOn ℝ (A ∪ B ∪ C) := by
    rw [hcov]; exact uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle hτ.1)
  have hTD := truncatedTriangle_subset_lowerRegion hdev hfill hτ.2
  have hsub : centreTriangle 0 τ ⊆ D := fun p hp => (hTD hp).2.2.2
  have hsol := hdev.2.2.2.2.2.1
  have hω : ContDiffOn ℝ 2 (pullbackRhoT (fun p => Real.log (Ω p))) (A ∪ B ∪ C) := by
    rw [hcov]
    exact contDiffOn_pullbackRhoT ((hsol.2.2.1.log
      (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')).mono hsub)
  have hr : ContDiffOn ℝ 3 (pullbackRhoT r) (A ∪ B ∪ C) := by
    rw [hcov]; exact contDiffOn_pullbackRhoT (hsol.2.2.2.1.mono hsub)
  have hφ : ContDiffOn ℝ 2 (pullbackRhoT φ) (A ∪ B ∪ C) := by
    rw [hcov]; exact contDiffOn_pullbackRhoT (hsol.2.2.2.2.1.mono hsub)
  have hg := topTwo_threePiece (α := α) hα
    hA hB hC cA cB cC cU uA uB uC uU hω hr hφ
  simpa only [hcov, A, B, C, truncatedTopTwo] using hg

end CriticalCollapse.CextO3
