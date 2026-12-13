module

public import CriticalCollapse.Proofs.MiscBGB.Families

@[expose] public section

namespace CriticalCollapse.MiscBGB

open Set Gt36

/-- S2-AT0-E source constant normalization (BDFAM-CLOSE section 2.3):
enlarging the common coefficient preserves the entire RR-65-4 conclusion,
including its lower bounds, all derivative rows and regularity clauses. -/
theorem rr65_enlarge {J : Type*} {n : ℕ}
    {De : J → Set (ℝ × ℝ)} {Omega2e re phie : J → ℝ × ℝ → ℝ}
    {uIn uEnd Ve : J → ℝ} {inverseChart : J → ℝ → ℝ} {A M : ℝ}
    (hA : 1 ≤ A) (hAM : A ≤ M) (hRR654 : ∀ j, ContDiffOn ℝ 3 (phie j) (Icc (uIn j) (uEnd j) ×ˢ Icc (Ve j) 0) ∧
      ContDiffOn ℝ 3 (fun q => Real.log ((Omega2e j) q)) (Icc (uIn j) (uEnd j) ×ˢ Icc (Ve j) 0) ∧
      ContDiffOn ℝ 4 (re j) (Icc (uIn j) (uEnd j) ×ˢ Icc (Ve j) 0) ∧ ∀ p ∈ Icc (uIn j) (uEnd j) ×ˢ Icc (Ve j) 0,
      A⁻¹ * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV (De j) (re j) p ∧
      partialV (De j) (re j) p ≤ A * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
      A⁻¹ * (|p.1| ^ (1 - 1 / (2 * (n : ℝ))) / (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ≤ bondiGamma (De j) (Omega2e j) (re j) p ∧
      bondiGamma (De j) (Omega2e j) (re j) p ≤ A * (|p.1| ^ (1 - 1 / (2 * (n : ℝ))) / (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
      A⁻¹ * |p.1| ^ (1 - 1 / (2 * (n : ℝ))) ≤ (Omega2e j) p ∧
      (Omega2e j) p ≤ A * |p.1| ^ (1 - 1 / (2 * (n : ℝ))) ∧
      |partialV (De j) (phie j) p| ≤ A * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ (n - 1) * |p.1| ^ (-1 / 2 : ℝ)) ∧
      |partialV (De j) (fun q => Real.log ((Omega2e j) q)) p| ≤ A * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2))) ∧
      |partialV (De j) (partialV (De j) (re j)) p| ≤ A * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 3) + |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) * |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) + |p.2| ^ (2 * (n : ℝ) - 2)) ∧
      |partialV (De j) (partialV (De j) (phie j)) p| ≤ A * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 2) + |(inverseChart j) p.2| ^ (n - 2) * |p.1| ^ (-1 / 2 : ℝ)) ∧
      |partialV (De j) (partialV (De j) (fun q => Real.log ((Omega2e j) q))) p| ≤ A * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 2) + |(inverseChart j) p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2))) ∧
      |partialV (De j) (partialV (De j) (partialV (De j) (re j))) p| ≤ A * (|p.1| ^ (3 * (1 - 1 / (2 * (n : ℝ))) + 4) + |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) * |(inverseChart j) p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) + |(inverseChart j) p.2| ^ (2 * (n : ℝ) - 3)) ∧
      |partialV (De j) (partialV (De j) (partialV (De j) (phie j))) p| ≤ A * (|p.1| ^ (3 * (1 - 1 / (2 * (n : ℝ))) + 3) + |(inverseChart j) p.2| ^ (n - 3) * |p.1| ^ (-1 / 2 : ℝ) + |(inverseChart j) p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) * |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1))) :
    ∀ j, ContDiffOn ℝ 3 (phie j) (Icc (uIn j) (uEnd j) ×ˢ Icc (Ve j) 0) ∧
      ContDiffOn ℝ 3 (fun q => Real.log ((Omega2e j) q)) (Icc (uIn j) (uEnd j) ×ˢ Icc (Ve j) 0) ∧
      ContDiffOn ℝ 4 (re j) (Icc (uIn j) (uEnd j) ×ˢ Icc (Ve j) 0) ∧ ∀ p ∈ Icc (uIn j) (uEnd j) ×ˢ Icc (Ve j) 0,
      M⁻¹ * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV (De j) (re j) p ∧
      partialV (De j) (re j) p ≤ M * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
      M⁻¹ * (|p.1| ^ (1 - 1 / (2 * (n : ℝ))) / (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ≤ bondiGamma (De j) (Omega2e j) (re j) p ∧
      bondiGamma (De j) (Omega2e j) (re j) p ≤ M * (|p.1| ^ (1 - 1 / (2 * (n : ℝ))) / (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
      M⁻¹ * |p.1| ^ (1 - 1 / (2 * (n : ℝ))) ≤ (Omega2e j) p ∧
      (Omega2e j) p ≤ M * |p.1| ^ (1 - 1 / (2 * (n : ℝ))) ∧
      |partialV (De j) (phie j) p| ≤ M * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ (n - 1) * |p.1| ^ (-1 / 2 : ℝ)) ∧
      |partialV (De j) (fun q => Real.log ((Omega2e j) q)) p| ≤ M * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2))) ∧
      |partialV (De j) (partialV (De j) (re j)) p| ≤ M * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 3) + |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) * |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) + |p.2| ^ (2 * (n : ℝ) - 2)) ∧
      |partialV (De j) (partialV (De j) (phie j)) p| ≤ M * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 2) + |(inverseChart j) p.2| ^ (n - 2) * |p.1| ^ (-1 / 2 : ℝ)) ∧
      |partialV (De j) (partialV (De j) (fun q => Real.log ((Omega2e j) q))) p| ≤ M * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 2) + |(inverseChart j) p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2))) ∧
      |partialV (De j) (partialV (De j) (partialV (De j) (re j))) p| ≤ M * (|p.1| ^ (3 * (1 - 1 / (2 * (n : ℝ))) + 4) + |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) * |(inverseChart j) p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) + |(inverseChart j) p.2| ^ (2 * (n : ℝ) - 3)) ∧
      |partialV (De j) (partialV (De j) (partialV (De j) (phie j))) p| ≤ M * (|p.1| ^ (3 * (1 - 1 / (2 * (n : ℝ))) + 3) + |(inverseChart j) p.2| ^ (n - 3) * |p.1| ^ (-1 / 2 : ℝ) + |(inverseChart j) p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) * |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1)) := by
  have hA0 : 0 < A := by linarith only [hA]
  have hM0 : 0 < M := hA0.trans_le hAM
  have hinv : M⁻¹ ≤ A⁻¹ := (inv_le_inv₀ hM0 hA0).2 hAM
  intro j
  refine ⟨(hRR654 j).1, (hRR654 j).2.1, (hRR654 j).2.2.1, ?_⟩
  intro p hp
  rcases (hRR654 j).2.2.2 p hp with
    ⟨hlr, hur, hlg, hug, hlo, huo, hphi1, hlog1, hr2, hphi2, hlog2, hr3, hphi3⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right hinv (by positivity)).trans hlr
  · exact hur.trans (mul_le_mul_of_nonneg_right hAM (by positivity))
  · exact (mul_le_mul_of_nonneg_right hinv (by positivity)).trans hlg
  · exact hug.trans (mul_le_mul_of_nonneg_right hAM (by positivity))
  · exact (mul_le_mul_of_nonneg_right hinv (by positivity)).trans hlo
  · exact huo.trans (mul_le_mul_of_nonneg_right hAM (by positivity))
  · exact hphi1.trans (mul_le_mul_of_nonneg_right hAM (by positivity))
  · exact hlog1.trans (mul_le_mul_of_nonneg_right hAM (by positivity))
  · exact hr2.trans (mul_le_mul_of_nonneg_right hAM (by positivity))
  · exact hphi2.trans (mul_le_mul_of_nonneg_right hAM (by positivity))
  · exact hlog2.trans (mul_le_mul_of_nonneg_right hAM (by positivity))
  · exact hr3.trans (mul_le_mul_of_nonneg_right hAM (by positivity))
  · exact hphi3.trans (mul_le_mul_of_nonneg_right hAM (by positivity))

end CriticalCollapse.MiscBGB
