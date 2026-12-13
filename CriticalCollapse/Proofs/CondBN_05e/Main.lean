module

public import CriticalCollapse.Proofs.Skel.BN_05e
public import CriticalCollapse.Proofs.Skel.P_exterior_region_epsilon_proposition_c_in_convergence_exterior
public import CriticalCollapse.Proofs.Skel.P_exterior_region_epsilon_proposition_c1_differences_exterior
public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_c_in_convergence
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_c_in_convergence
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_2_proposition_c_in_convergence

@[expose] public section

namespace CriticalCollapse.Cond

open Set

set_option autoImplicit false

private theorem join_radial_estimates {a b c B : ℝ} {J : Set ℝ} {g f : ℝ → ℝ}
    (hab : a < b) (hbc : b < c) (hReg : ContDiffOn ℝ 3 g (Icc a c)) :
    let estimate := fun I : Set ℝ => I ⊆ J ∧ ∀ ρ ∈ I, ∀ i : ℕ, i ≤ 2 →
      |iteratedDerivWithin i g I ρ - iteratedDerivWithin i f J ρ| ≤ B
    estimate (Icc a b) → estimate (Icc b c) → estimate (Icc a c) := by
  intro estimate hLeft hRight
  have hCover : Icc a b ∪ Icc b c = Icc a c := Icc_union_Icc_eq_Icc hab.le hbc.le
  have hTransfer {l r ρ : ℝ} {i : ℕ} (hlr : l < r) (hSub : Icc l r ⊆ Icc a c)
      (hρ : ρ ∈ Icc l r) (hi : i ≤ 2) :
      iteratedDerivWithin i g (Icc l r) ρ = iteratedDerivWithin i g (Icc a c) ρ := by
    have hi3 : (i : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hi.trans (by decide : 2 ≤ 3)
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
    rw [iteratedFDerivWithin_subset hSub (uniqueDiffOn_Icc hlr)
      (uniqueDiffOn_Icc (hab.trans hbc)) (hReg.of_le hi3) hρ]
  refine ⟨hCover ▸ union_subset hLeft.1 hRight.1, ?_⟩
  intro ρ hρ i hi
  rw [← hCover] at hρ
  rcases hρ with hρ | hρ
  · rw [← hTransfer hab (Icc_subset_Icc le_rfl hbc.le) hρ hi]
    exact hLeft.2 ρ hρ i hi
  · rw [← hTransfer hbc (Icc_subset_Icc hab.le le_rfl) hρ hi]
    exact hRight.2 ρ hρ i hi

set_option linter.unusedVariables false in
/-- Assemble the cone-specific bounds supplied by the BN-05e interface.
The five predecessor parameters preserve the registered dependency signature. -/
theorem BN_05e_of_skel
    (h_P_exterior_region_epsilon_proposition_c_in_convergence_exterior :
      Skel.P_exterior_region_epsilon_proposition_c_in_convergence_exterior)
    (h_P_exterior_region_epsilon_proposition_c1_differences_exterior :
      Skel.P_exterior_region_epsilon_proposition_c1_differences_exterior)
    (h_P_region_i_epsilon_proposition_c_in_convergence :
      Skel.P_region_i_epsilon_proposition_c_in_convergence)
    (h_P_region_ii_epsilon_part_1_proposition_c_in_convergence :
      Skel.P_region_ii_epsilon_part_1_proposition_c_in_convergence)
    (h_P_region_ii_epsilon_part_2_proposition_c_in_convergence :
      Skel.P_region_ii_epsilon_part_2_proposition_c_in_convergence) : Skel.BN_05e := by
  unfold Skel.BN_05e
  intro n hn Λ hΛ c η hη uIn huIn V₀ VSharp hVSharp Ωb rb φb K r φ
    εI εS₁ εS₂ εE εR hεI hεS₁ hεS₂ hεE hεR T VCut R X J Jε f fε F ρI ρS ρE
    εStar hGeometry estimate hI hS₁ hS₂ hE RE hRadius
  obtain ⟨CI, hCI, hI⟩ := hI
  obtain ⟨CS₁, hCS₁, hS₁⟩ := hS₁
  obtain ⟨CS₂, hCS₂, hS₂⟩ := hS₂
  obtain ⟨CE, hCE, hE⟩ := hE
  obtain ⟨CR, hCR, hRadius⟩ := hRadius
  let C := CI + CS₁ + CS₂ + CE + CR
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro ε hε
  obtain ⟨h0I, hIS, hSE, hEX, hReg⟩ := hGeometry ε hε
  have hBounds := hε
  simp only [εStar, mem_Ioo, lt_min_iff] at hBounds
  obtain ⟨hε0, _, ⟨hεI', hεS₁'⟩, ⟨hεS₂', hεE'⟩, hεR'⟩ := hBounds
  have hRaise {C' : ℝ} {I : Set ℝ} (hC' : C' ≤ C) (h : estimate C' ε I) :
      estimate C ε I :=
    ⟨h.1, fun ρ hρ i hi => (h.2 ρ hρ i hi).trans (mul_le_mul_of_nonneg_right hC' hε0.le)⟩
  have hFirst := hRaise (by dsimp [C]; linarith) (hI ε ⟨hε0, hεI'⟩)
  have hStrip₁ := hRaise (by dsimp [C]; linarith) (hS₁ ε ⟨hε0, hεS₁'⟩)
  have hStrip₂ := hRaise (by dsimp [C]; linarith) (hS₂ ε ⟨hε0, hεS₂'⟩)
  have hExterior := hRaise (by dsimp [C]; linarith) (hE ε ⟨hε0, hεE'⟩)
  have hInner : estimate C ε (Icc 0 (ρS ε)) :=
    join_radial_estimates h0I hIS (hReg.mono (Icc_subset_Icc le_rfl (hSE.trans hEX).le))
      hFirst hStrip₁
  have hInterior : estimate C ε (Icc 0 (ρE ε)) :=
    join_radial_estimates (h0I.trans hIS) hSE (hReg.mono (Icc_subset_Icc le_rfl hEX.le))
      hInner hStrip₂
  refine ⟨join_radial_estimates (h0I.trans (hIS.trans hSE)) hEX hReg hInterior hExterior, ?_⟩
  intro w hw
  have hCRle : CR ≤ C := by dsimp [C]; linarith
  exact (hRadius ε ⟨hε0, hεR'⟩ w hw).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCRle hε0.le) (Real.rpow_nonneg (abs_nonneg _) _))

end CriticalCollapse.Cond
