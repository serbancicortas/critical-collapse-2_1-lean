module

public import CriticalCollapse.Proofs.CextO3.JOpenGeometry
public import CriticalCollapse.Proofs.CextO2.Persistence

@[expose] public section

namespace CriticalCollapse.CextO3

open Set CentreExt CextO CextO2
open scoped ENNReal

/-- Graph node GT-CT-PERS-L#J-open, actual model-chart GLUE on the
restart-closer cover. This exports the exact
quantitative step after the analytic far and restart pieces are bounded. -/
theorem truncatedTopTwo_jOpen_glue {Λ R a α τ η ε ε' : ℝ}
    {d : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hα : 1/2 < α) (hτ : 0 < τ) (hη : 0 < η) (hητ : η ≤ τ)
    (hε : 0 < ε) (hε' : ε ≤ ε') (hend : τ+ε < a) :
    truncatedTopTwo α (τ+ε) Ω r φ ≤ 6 * (
      truncatedTopTwo α τ Ω r φ +
      topTwo α (rhoTDomain (jOpenFarCap τ η ε ε'))
        (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) +
      topTwo α (rhoTDomain (centreTriangle (τ-η) (τ+ε)))
        (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ)) := by
  let A := rhoTDomain (centreTriangle 0 τ)
  let B := rhoTDomain (jOpenFarCap τ η ε ε')
  let C := rhoTDomain (centreTriangle (τ-η) (τ+ε))
  have hPieces := jOpen_threePieceClosedConvex τ η ε ε'
  have hA : IsClosed A := rhoTDomain_isClosed hPieces.1
  have hB : IsClosed B := rhoTDomain_isClosed hPieces.2.1
  have hC : IsClosed C := rhoTDomain_isClosed hPieces.2.2.1
  have cA : Convex ℝ A := rhoTDomain_convex hPieces.2.2.2.1
  have cB : Convex ℝ B := rhoTDomain_convex hPieces.2.2.2.2.1
  have cC : Convex ℝ C := rhoTDomain_convex hPieces.2.2.2.2.2
  have uA : UniqueDiffOn ℝ A := uniqueDiffOn_rhoTDomain
    (uniqueDiffOn_centreTriangle hτ)
  have uB : UniqueDiffOn ℝ B := uniqueDiffOn_rhoTDomain
    (jOpenFarCap_uniqueDiff hτ hη hητ hε.le hε')
  have uC : UniqueDiffOn ℝ C := uniqueDiffOn_rhoTDomain
    (uniqueDiffOn_centreTriangle (by linarith))
  have hcov : A ∪ B ∪ C = rhoTDomain (centreTriangle 0 (τ+ε)) := by
    rw [jOpen_threePieceCover hτ hη hητ hε.le hε']
    rfl
  have cU : Convex ℝ (A ∪ B ∪ C) := by
    rw [hcov]; exact rhoTDomain_convex (convex_centreTriangle _ _)
  have uU : UniqueDiffOn ℝ (A ∪ B ∪ C) := by
    rw [hcov]; exact uniqueDiffOn_rhoTDomain
      (uniqueDiffOn_centreTriangle (by linarith))
  have hTD := truncatedTriangle_subset_lowerRegion hdev hfill hend
  have hsub : centreTriangle 0 (τ+ε) ⊆ D := fun p hp => (hTD hp).2.2.2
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
  simpa only [hcov,A,B,C,truncatedTopTwo] using hg

/-- Graph node GT-CT-PERS-L#J-open, final analytic GLUE consequence
: finite old, far, and restarted top-two norms
make the next truncated norm finite on the actual model chart. -/
theorem jOpen_finite_of_piece_finite {Λ R a α τ η ε ε' : ℝ}
    {d : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hα : 1/2 < α) (hτ : 0 < τ) (hη : 0 < η) (hητ : η ≤ τ)
    (hε : 0 < ε) (hε' : ε ≤ ε') (hend : τ+ε < a)
    (hold : truncatedTopTwo α τ Ω r φ < ⊤)
    (hfar : topTwo α (rhoTDomain (jOpenFarCap τ η ε ε'))
      (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) < ⊤)
    (hrestart : topTwo α (rhoTDomain (centreTriangle (τ-η) (τ+ε)))
      (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) < ⊤) :
    truncatedTopTwo α (τ+ε) Ω r φ < ⊤ := by
  exact (truncatedTopTwo_jOpen_glue hdev hfill hα hτ hη hητ hε hε' hend).trans_lt
    (ENNReal.mul_lt_top (by norm_num)
      (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hold,hfar⟩,hrestart⟩))

/-- Graph node GT-CT-PERS-L#J-open, existential restart assembly
: once the analytic far and CTX-VC restart
pieces have finite top-two size for a permissible closer vertex, the
finite-value set is open. The source cover and GLUE are discharged here. -/
theorem gtCtPersL_jOpen_of_piece_inputs {Λ R a α : ℝ}
    {d : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D) (hα : 1/2 < α)
    (hpieces : ∀ τ ∈ Ioo 0 a, truncatedTopTwo α τ Ω r φ < ⊤ →
      ∃ η ε ε' : ℝ, 0 < η ∧ η ≤ τ ∧ 0 < ε ∧ ε ≤ ε' ∧ τ+ε' < a ∧
        topTwo α (rhoTDomain (jOpenFarCap τ η ε ε'))
          (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) < ⊤ ∧
        topTwo α (rhoTDomain (centreTriangle (τ-η) (τ+ε)))
          (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) < ⊤) :
    ∀ τ ∈ Ioo 0 a, truncatedTopTwo α τ Ω r φ < ⊤ →
      ∃ s ∈ Ioo τ a, truncatedTopTwo α s Ω r φ < ⊤ := by
  intro τ hτ hfin
  obtain ⟨η,ε,ε',hη,hητ,hε,hε',hend,hfar,hrestart⟩ := hpieces τ hτ hfin
  refine ⟨τ+ε,⟨by linarith,by linarith⟩,?_⟩
  exact jOpen_finite_of_piece_finite hdev hfill hα hτ.1 hη hητ hε hε'
    (by linarith) hfin hfar hrestart

end CriticalCollapse.CextO3
