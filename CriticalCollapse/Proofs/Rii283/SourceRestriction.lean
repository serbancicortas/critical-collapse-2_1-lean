module

public import CriticalCollapse.Proofs.R1fu287.Main
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

namespace CriticalCollapse.Rii283

open Set

/-- Graph nodes P:bound-on-j-lemma and P:bound-on-j-lemma#bulk-phi-product
(arXiv v1 L.969–973, L.1475, L.1533–1543): a solution on the actual bootstrap
extension restricts to the source Region I. Its unique-derivative geometry is
proved at a uniform smallness cutoff; it is not inferred by arbitrary set
restriction. This removes a redundant Region I solution bundle from consumers. -/
theorem regionI_solution_of_extension (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ D : Set (ℝ × ℝ), ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      regionI c Λ uIn ⊆ D → IsDoubleNullSolution 2 Λ D Ω2 r φ →
      IsDoubleNullSolution 2 Λ (regionI c Λ uIn) Ω2 r φ := by
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  let K : ℝ := (4 : ℝ) ^ (-2 - 1 / (2 * q)) * |Λ| ^ (1 / q)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hqlo : 3 / 4 ≤ q := by dsimp [q]; rw [le_div_iff₀ (by positivity)]; linarith
  have hqhi : q < 1 := by dsimp [q]; exact (div_lt_one (by positivity)).2 (by linarith)
  have hΛabs : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hK : 0 < K := by dsimp [K]; positivity
  let U := Riabc272.bootstrapThreshold Λ q K
  have hU : 0 < U := Riabc272.riaBc_threshold_positive hΛ hqlo hqhi hK
  refine ⟨U, hU, ?_⟩
  intro c hc uIn huIn D Ω2 r φ hSub hSol
  have hKc : R1fu287.r1fK c |Λ| = K := by simp only [R1fu287.r1fK, zC, hc]; rfl
  have hcut : |uIn| ≤ Riabc272.bootstrapThreshold Λ (c ^ 2) (R1fu287.r1fK c |Λ|) := by
    rw [hKc, hc, abs_of_neg huIn.2]
    linarith only [huIn.1]
  have hRI : UniqueDiffOn ℝ (regionI c Λ uIn) := R1fu287.regionI_uniqueDiffOn hΛ
    (by rw [hc]; exact hqlo) (by rw [hc]; exact hqhi) huIn.2 hcut
  exact Model2.isDoubleNullSolution_mono hSol hSub hRI

end CriticalCollapse.Rii283
