module

public import CriticalCollapse.Proofs.MiscBGB.U9Closed
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_bondi_differences.ChartGeometry

@[expose] public section

namespace CriticalCollapse.Cond

open Set NCData Elem Ri211 DoubleNull

/-- Radius margins on the original background chart, obtained by
restricting the landed uniform Region I solution. -/
theorem background_radius_margins {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) (0 : ℝ), ∀ Ω r φ : ℝ × ℝ → ℝ,
      let c := b0c n
      let D := regionK (c^2) (curveCoeffEps c Λ 0) uIn
      IsDoubleNullSolution 3 Λ D Ω r φ →
      HasCenterData D (phiCenterLog c) Ω r φ →
      ∀ p ∈ D, partialV D r p ∈ Icc (1/4 : ℝ) (3/4) ∧
        -partialU D r p ∈ Icc (1/4 : ℝ) (3/4) ∧
        r p ≤ 3*(p.2-p.1)/4 ∧
        |partialV D (partialV D r) p| ≤ C*r p*|p.1/p.2|^(c^2+1) := by
  obtain ⟨C₀, hC₀, C, hC, U, hU, hU₁, hcut, e, he, he₁, hsub, H⟩ :=
    MiscBGB.u9Bg hn hΛ
  refine ⟨U, hU, C, hC, ?_⟩
  intro uIn hu Ω r φ c D hs hc p hp
  have huabs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  obtain ⟨Ω', r', φ', hBounds, hEq, hBg⟩ :=
    H 0 uIn (by norm_num) (by norm_num) hu.2 huabs c (Or.inl rfl)
  let E := regionK (c^2) ((4 : ℝ) ^ (zC c - 1) * |Λ| ^ (1 / c^2)) uIn
  have hD : D = regionK (c^2) ((4 : ℝ) ^ zC c * |Λ| ^ (1 / c^2)) uIn := by
    simp only [D, curveCoeffEps, zEps, cEps, sub_zero, one_mul, zC, Real.rpow_eq_pow]
  have hDE : D ⊆ E := hD.symm ▸ (hBg rfl).2.2.2.2.1
  obtain ⟨_, hr, _⟩ := hEq Ω r φ (LocRi191.gtContU_solution_two (hD ▸ hs)) (hD ▸ hc)
  have hre : EqOn r' r D := hD.symm ▸ hr
  have hsolE : IsDoubleNullSolution 3 Λ E Ω' r' φ' := hBounds.1 3 (by norm_num)
  have hdr := hsolE.2.2.2.1.differentiableOn (by norm_num) p (hDE hp)
  have hV := Model2.partialV_subset hDE hs.2.1 hp hdr
  have hU' := Model2.partialU_subset hDE hs.2.1 hp hdr
  have hRows := hBounds.2.2.2.2.2.2.2.2.1.1 p (hDE hp)
  have hr2 := (hBounds.2.2.2.2.2.2.2.2.1.2.1 p (hDE hp)).2.2.2.2
  have ev : EqOn (partialV D r) (partialV E r') D := fun q hq =>
    (partialV_congr hre hq).symm.trans
      (Model2.partialV_subset hDE hs.2.1 hq (hsolE.2.2.2.1.differentiableOn (by norm_num) q (hDE hq)))
  have evv := Model2.partialV_subset hDE hs.2.1 hp
    (differentiableWithinAt_partialV (hsolE.2.2.2.1.of_le (by norm_num)) hsolE.2.1 (hDE hp))
  rw [← partialV_congr hre hp, ← partialU_congr hre hp, hV, hU',
    ← hre hp, partialV_congr ev hp, evv]
  refine ⟨⟨hRows.1.1, hRows.1.2.1⟩, ⟨hRows.1.2.2.1, hRows.1.2.2.2.1⟩,
    by linarith only [hRows.1.2.2.2.2.2.1], ?_⟩
  rw [abs_div]
  exact hr2.trans_eq (by ring)

end CriticalCollapse.Cond
