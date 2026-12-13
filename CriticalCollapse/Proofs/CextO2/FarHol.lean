module

public import CriticalCollapse.Proofs.CextO2.BaseBounds
public import CriticalCollapse.Proofs.CextO2.FarGeometry

@[expose] public section

namespace CriticalCollapse.CextO2

open Set CentreExt BdBondi CtxHol

/-- Graph node CTX-STRIP, HOL application:
the landed P1 and HOL theorems give all three far-band estimates directly
from source (K). Constants precede tau, data, developments and fields.
The tangential edge norms retain their exact landed definitions. -/
theorem ctxStrip_farHol (K a L ε : ℝ) (hK : 0 < K) (ha : 0 ≤ a) (hε : 0 < ε) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∀ (Λ R α τ : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      |Λ| = L → 1/2 < α → α < 1 → 3*ε < τ → τ < a →
      IsDevelopment 2 Λ R d D Ω r φ →
      centreTriangle 0 a \ {(a,a)} ⊆ D →
      LowerBounds K (lowerRegion a D) D Ω r φ →
      interiorHolder 1 α (farBand ε τ) Ω r φ ≤ ENNReal.ofReal C₁ *
        (1 + edgeOne α 0 (τ-3*ε) (τ-2*ε) τ Ω r φ) ∧
      interiorTwoSup (farBand ε τ) Ω r φ ≤ ENNReal.ofReal C₂ *
        (1 + edgeTwoSup 0 (τ-3*ε) (τ-2*ε) τ Ω r φ) ∧
      interiorHolder 2 α (farBand ε τ) Ω r φ ≤ ENNReal.ofReal C₂ *
        (1 + edgeTwoSup 0 (τ-3*ε) (τ-2*ε) τ Ω r φ +
          edgeTwo α 0 (τ-3*ε) (τ-2*ε) τ Ω r φ) := by
  obtain ⟨C₁,C₂,hC₁,hC₂,hH⟩ := (ctxHol L (ε/K) (holBaseSize K a L) (div_pos hε hK)).2
    (2*a) (by linarith)
  refine ⟨C₁,C₂,hC₁,hC₂,?_⟩
  intro Λ R α τ d D Ω r φ hΛ hα0 hα1 hτ0 hτa hdev hfill hb
  have hu : (0:ℝ) < τ-3*ε := by linarith
  have hv : τ-2*ε < τ := by linarith
  have hQ : UniqueDiffOn ℝ (farBand ε τ) := (uniqueDiffOn_Icc hu).prod (uniqueDiffOn_Icc hv)
  have hsub := ctxStrip_far_subset_lowerRegion hdev hfill hε.le hτa
  have hsol := Model2.isDoubleNullSolution_mono hdev.2.2.2.2.2.1
    (fun p hp => (hsub hp).2.2.2) hQ
  have hbase := ctxPersStep0_holBaseBounds hdev hb hsub hQ (fun _ hp => ctxStrip_far_separation hp)
  rw [hΛ] at hbase
  have hh := hH Λ (by rw [hΛ]) α hα0 hα1 0 (τ-2*ε) (τ-3*ε) (2*ε)
    hu (by linarith) (by linarith) Ω r φ
  have hEq : Icc (0:ℝ) (0+(τ-3*ε)) ×ˢ Icc (τ-2*ε) (τ-2*ε+2*ε) = farBand ε τ := by
    simp only [zero_add, show τ-2*ε+2*ε=τ by ring, farBand]
  dsimp only at hh
  rw [hEq] at hh
  simpa only [zero_add, show τ-2*ε+2*ε=τ by ring] using hh hsol hbase

end CriticalCollapse.CextO2
