module

public import CriticalCollapse.Proofs.MiscBGB.EndpointConversion
public import CriticalCollapse.Proofs.MiscBGB.GeometryEnlarge

@[expose] public section

namespace CriticalCollapse.MiscBGB

open Set Gt36

/-- S2-AT0-E assembly (BDFAM-CLOSE section 2.3): the complete strip
geometry rows, scalar-free radius bounds and separately derived scalar
transport give every endpoint family with one constant before the index. -/
theorem endpoint_uniform_core {J : Type*} {n : ℕ} (hn : 4 ≤ n)
    {De : J → Set (ℝ × ℝ)} {Omega2e re phie : J → ℝ × ℝ → ℝ}
    {uIn uEnd Ve : J → ℝ} {inverseChart : J → ℝ → ℝ}
    {Lambda A Cr Cru Cg Cn : ℝ}
    (hA : 1 ≤ A) (hCr : 0 < Cr) (hCru : 0 < Cru) (hCg : 0 < Cg) (hCn : 0 < Cn)
    (hInverse0 : ∀ j, inverseChart j 0 = 0)
    (hsol : ∀ j, IsDoubleNullSolution 3 Lambda (De j) (Omega2e j) (re j) (phie j))
    (hi : ∀ j, De j ⊆ closure (interior (De j)))
    (hDomain : ∀ j, Icc (uIn j) (uEnd j) ×ˢ Icc (Ve j) 0 ⊆ De j)
    (hu : ∀ j, uIn j ≤ uEnd j ∧ uEnd j < 0) (hw : ∀ j, Ve j ≤ 0)
    (hC0 : ∀ j p, p ∈ Icc (uIn j) (uEnd j) ×ˢ Icc (Ve j) 0 →
      Cr⁻¹ * |p.1| ≤ re j p ∧ re j p ≤ Cr * |p.1| ∧
      |partialU (De j) (re j) p| ≤ Cru ∧ |bondiGammabar (De j) (re j) p| ≤ Cg)
    (hScalar : ∀ j p, p ∈ Icc (uIn j) (uEnd j) ×ˢ Icc (Ve j) 0 →
      |partialU (De j) (phie j) p| ≤ Cn * |p.1| ^ (-1 : ℝ))
    (hRR654 : ∀ j, ContDiffOn ℝ 3 (phie j) (Icc (uIn j) (uEnd j) ×ˢ Icc (Ve j) 0) ∧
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
    ∃ Ce > 0, ∀ j u, u ∈ Icc (uIn j) (uEnd j) →
      (∀ q : KFamily, |q.value (De j) (Omega2e j) (re j) (phie j) (u, 0)| ≤
        Ce * |u| ^ (-q.weight)) ∧ |bondiGammabar (De j) (re j) (u, 0)| ≤ Ce := by
  obtain ⟨M, hM, hAM, hCrM, hCruM, hCgM, hCnM⟩ :
      ∃ M : ℝ, 1 ≤ M ∧ A ≤ M ∧ Cr ≤ M ∧ Cru ≤ M ∧ Cg ≤ M ∧ Cn ≤ M := by
    refine ⟨1 + A + Cr + Cru + Cg + Cn, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals linarith only [hA, hCr, hCru, hCg, hCn]
  have hM0 : 0 < M := by linarith only [hM]
  have hRRm := rr65_enlarge (J := J) (n := n) (De := De)
    (Omega2e := Omega2e) (re := re) (phie := phie) (uIn := uIn) (uEnd := uEnd)
    (Ve := Ve) (inverseChart := inverseChart) hA hAM hRR654
  clear hRR654 hA
  let P := M ^ 3
  let Ce0 := 1 + P + P ^ 2 + (P ^ 3 + P ^ 5) + P ^ 6 +
    (P ^ 11 + P ^ 5 + 2 * P ^ 4 * (P ^ 3 + P ^ 5)) +
    |Lambda| * P ^ 2 + |Lambda| * (P + P ^ 7)
  have hCe0 : 0 < Ce0 := by dsimp [Ce0, P]; positivity
  refine ⟨Ce0 + Cg, add_pos hCe0 hCg, ?_⟩
  intro j u huI
  have hCj := hC0 j
  have hNj := hScalar j
  have hB : ∀ p ∈ Icc (uIn j) (uEnd j) ×ˢ Icc (Ve j) 0,
      M⁻¹ * |p.1| ≤ re j p ∧ re j p ≤ M * |p.1| ∧
      |partialU (De j) (re j) p| ≤ M ∧ |bondiGammabar (De j) (re j) p| ≤ 2 * M ∧
      |partialU (De j) (phie j) p| ≤ M * |p.1| ^ (-1 : ℝ) ∧
      |partialV (De j) (phie j) p| ≤ M *
        (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ (n - 1) * |p.1| ^ (-1 / 2 : ℝ)) := by
    intro p hp
    have hrc := hCj p hp
    have hphi := hNj p hp
    rcases (hRRm j).2.2.2 p hp with ⟨_, _, _, _, _, _, hG1, _⟩
    refine ⟨?_, hrc.2.1.trans (mul_le_mul_of_nonneg_right hCrM (abs_nonneg _)),
      hrc.2.2.1.trans hCruM, ?_, ?_, hG1⟩
    · exact (mul_le_mul_of_nonneg_right ((inv_le_inv₀ hM0 hCr).2 hCrM)
        (abs_nonneg _)).trans hrc.1
    · exact hrc.2.2.2.trans (by linarith only [hCgM, hM])
    · exact hphi.trans (mul_le_mul_of_nonneg_right hCnM (by positivity))
  obtain ⟨C, hCEq, hC, hFamilies⟩ := endpoint_of_geometry_and_scalar (De := De j)
    (S := Icc (uIn j) (uEnd j) ×ˢ Icc (Ve j) 0) (I := Icc (uIn j) (uEnd j))
    (Omega2e := Omega2e j) (re := re j) (phie := phie j)
    (Lambda := Lambda) (A := M) (inverseChart := inverseChart j) hn hM (hInverse0 j)
    (hsol j) (hi j) (hDomain j)
    (fun t ht => ht.2.trans_lt (hu j).2)
    (fun t ht => ⟨ht, hw j, le_rfl⟩) hB (hRRm j)
  change C = Ce0 at hCEq
  rw [hCEq] at hFamilies
  refine ⟨fun q => (hFamilies u huI q).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hCg] : Ce0 ≤ Ce0 + Cg) (by positivity)), ?_⟩
  exact (hCj (u, 0) ⟨huI, hw j, le_rfl⟩).2.2.2.trans (by linarith only [hCe0])

end CriticalCollapse.MiscBGB
