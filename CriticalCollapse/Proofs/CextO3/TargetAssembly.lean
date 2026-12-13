module

public import CriticalCollapse.Proofs.CextO3.Recurrence
public import CriticalCollapse.Proofs.CextO3.JOpenGlue
public import CriticalCollapse.Proofs.CextO3.SourceBounds
public import CriticalCollapse.Proofs.CextO2.Assembly

@[expose] public section

namespace CriticalCollapse.CextO3

open Set CentreExt CextO CextO2 BdBondi
open scoped ENNReal

/-- Graph node GT-CT-CEXT-O, conditional producer-level handoff
.
The landed far estimate, exact three-piece GLUE, fixed-step recurrence,
J-open cover/GLUE, source `(K)` transfer, extension are proved.
Remaining inputs are precisely the uniform base bound, the CTX-NEAR
level-two estimate, and finite far/restart analytic pieces from CTX-VC. -/
theorem gtCtCextO_of_base_near_jPieces
    (K M R α L ε C_T b : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (hα : 1/2 < α ∧ α < 1) (hε : 0 < ε) (hCT : 0 ≤ C_T) (hb : 0 ≤ b)
    (hnear : ∀ (Λ R' τ : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ))
      (Ω r φ : ℝ × ℝ → ℝ),
      |Λ| = L → 2*R ≤ 2*R' → 3*ε < τ → τ < 2*R →
      IsDevelopment 2 Λ R' d D Ω r φ →
      YClass.MemY α R' d → YClass.yNorm α R' d ≤ M →
      centreTriangle 0 (2*R) \ {(2*R,2*R)} ⊆ D →
      LowerBounds K (lowerRegion (2*R) D) D Ω r φ →
      truncatedTopTwo α τ Ω r φ < ⊤ →
      topTwo α (rhoTDomain (nearTriangle ε τ))
        (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) ≤
        ENNReal.ofReal C_T * (1 + truncatedTopTwo α (τ-ε) Ω r φ +
          topTwo α (rhoTDomain (farBand ε τ))
            (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ)))
    (Λ : ℝ) (hΛ : Λ < 0) (d : ℝ → ℝ) (D : Set (ℝ × ℝ))
    (Ω r φ : ℝ × ℝ → ℝ)
    (hL : |Λ| = L) (hd : YClass.MemY α R d)
    (hdNorm : YClass.yNorm α R d ≤ M)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (ho : topVertex R ∉ D) (hfill : puncturedTriangle R ⊆ D)
    (hK : ∀ p ∈ puncturedTriangle R,
      |partialU D φ p|+|partialV D φ p| ≤ K ∧
      K⁻¹ ≤ Ω p ∧ Ω p ≤ K ∧
      K⁻¹ ≤ partialV D r p ∧ partialV D r p ≤ K ∧
      K⁻¹ ≤ -partialU D r p ∧ -partialU D r p ≤ K)
    (hbase : ∀ τ ∈ Ioo 0 (2*R), τ ≤ 3*ε →
      truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal b)
    (hpieces : ∀ τ ∈ Ioo 0 (2*R), truncatedTopTwo α τ Ω r φ < ⊤ →
      ∃ η ε₁ ε' : ℝ, 0 < η ∧ η ≤ τ ∧ 0 < ε₁ ∧ ε₁ ≤ ε' ∧ τ+ε' < 2*R ∧
        topTwo α (rhoTDomain (jOpenFarCap τ η ε₁ ε'))
          (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) < ⊤ ∧
        topTwo α (rhoTDomain (centreTriangle (τ-η) (τ+ε₁)))
          (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) < ⊤) :
    ∃ Ω' r' φ' : ℝ × ℝ → ℝ,
      EqOn Ω' Ω D ∧ EqOn r' r D ∧ EqOn φ' φ D ∧
      IsDevelopment 2 Λ R d (domainOfDependence R) Ω' r' φ' ∧
      domainOfDependence R = D ∪ {topVertex R} ∧
      r' (topVertex R) = 0 ∧
      hawkingMass Λ (domainOfDependence R) Ω' r' (topVertex R) = 0 := by
  have hfill' : centreTriangle 0 (2*R) \ {(2*R,2*R)} ⊆ D := hfill
  have hbound := cextO_sourceLowerBounds hdev ho hK
  have hK0 : 0 < K := lt_of_lt_of_le (by norm_num : (0:ℝ)<1)
    (cextO_sourceOneLeK hdev ho hK)
  obtain ⟨A,B,hA,hB,hstepAll⟩ :=
    gtCtPersL_oneStep_of_near K M (2*R) L ε α C_T hK0 hM
      (by linarith) hε hα.1 hα.2 hCT hnear
  have hstep : ∀ τ ∈ Ioo 0 (2*R), 3*ε < τ →
      truncatedTopTwo α τ Ω r φ < ⊤ →
      truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal B +
        ENNReal.ofReal A * truncatedTopTwo α (τ-ε) Ω r φ := by
    intro τ hτ hτ3 hfin
    exact hstepAll Λ R τ d D Ω r φ hL le_rfl hτ3 hτ.2
      hdev hd hdNorm hfill' hbound hfin
  have hopen := gtCtPersL_jOpen_of_piece_inputs hdev hfill' hα.1 hpieces
  exact gtCtCextO_of_iteration_inputs Λ α R M K d D Ω r φ
    hΛ hα hR hM hd hdNorm hdev ho hfill hK
    hε hA hB hb hbase hstep hopen

end CriticalCollapse.CextO3
