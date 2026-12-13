module

public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.GarfProv.Bridge

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set

/-- Graph node B0-SOL, equation-pasting step:
once the three fields have the source regularity on the union, all five
frozen double-null equations and lapse positivity transfer from the source
sides. This includes both Raychaudhuri equations, with their differentiated
fluxes, and does not assume the equations on the glued domain. -/
theorem glue_solution_of_regular_union {D1 D2 : Set (ℝ × ℝ)} {Λ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (h1 : IsDoubleNullSolution 3 Λ D1 Ω r φ)
    (h2 : IsDoubleNullSolution 3 Λ D2 Ω r φ)
    (hΩ : ContDiffOn ℝ 3 Ω (D1 ∪ D2))
    (hr : ContDiffOn ℝ 4 r (D1 ∪ D2))
    (hφ : ContDiffOn ℝ 3 φ (D1 ∪ D2)) :
    IsDoubleNullSolution 3 Λ (D1 ∪ D2) Ω r φ := by
  let U := D1 ∪ D2
  have hU : UniqueDiffOn ℝ U := by
    intro p hp
    rcases hp with hp | hp
    · exact (h1.2.1 p hp).mono subset_union_left
    · exact (h2.2.1 p hp).mono subset_union_right
  have hpos : ∀ p ∈ U, 0 < Ω p := by
    intro p hp
    rcases hp with hp | hp
    · exact h1.2.2.2.2.2.1 p hp
    · exact h2.2.2.2.2.2.1 p hp
  refine ⟨by norm_num,hU,hΩ,hr,hφ,hpos,?_⟩
  have patch {S : Set (ℝ × ℝ)} (hS : IsDoubleNullSolution 3 Λ S Ω r φ)
      (hSU : S ⊆ U) {p : ℝ × ℝ} (hp : p ∈ S) :
      2 * r p * partialU U (partialV U φ) p =
        -(partialU U r p * partialV U φ p) - partialV U r p * partialU U φ p ∧
      2 * partialU U (partialV U r) p = Λ * Ω p * r p ∧
      2 * partialU U (partialV U (fun q => Real.log (Ω q))) p =
        -2 * partialU U φ p * partialV U φ p + Λ * Ω p ∧
      partialU U (fun q => (Ω q)⁻¹ * partialU U r q) p =
        -((Ω p)⁻¹ * r p * partialU U φ p ^ 2) ∧
      partialV U (fun q => (Ω q)⁻¹ * partialV U r q) p =
        -((Ω p)⁻¹ * r p * partialV U φ p ^ 2) := by
    have hSd := hS.2.1
    have eU {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) :
        EqOn (partialU S f) (partialU U f) S :=
      fun q hq => Model2.partialU_subset hSU hSd hq
        ((hf.differentiableOn (by norm_num)) q (hSU hq))
    have eV {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) :
        EqOn (partialV S f) (partialV U f) S :=
      fun q hq => Model2.partialV_subset hSU hSd hq
        ((hf.differentiableOn (by norm_num)) q (hSU hq))
    have eUV {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) :
        partialU S (partialV S f) p = partialU U (partialV U f) p := by
      rw [DoubleNull.partialU_congr (eV hf) hp]
      exact Model2.partialU_subset hSU hSd hp
        ((DoubleNull.contDiffOn_partialV (n := 1) hf hU).differentiableOn one_ne_zero p (hSU hp))
    have hΩ2 : ContDiffOn ℝ 2 Ω U := hΩ.of_le (by norm_num)
    have hr2 : ContDiffOn ℝ 2 r U := hr.of_le (by norm_num)
    have hφ2 : ContDiffOn ℝ 2 φ U := hφ.of_le (by norm_num)
    have hl2 : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) U :=
      hΩ2.log (fun q hq => (hpos q hq).ne')
    have hi : ContDiffOn ℝ 1 (fun q => (Ω q)⁻¹) U :=
      (hΩ2.of_le (by norm_num)).inv (fun q hq => (hpos q hq).ne')
    have hfu : ContDiffOn ℝ 1 (fun q => (Ω q)⁻¹ * partialU U r q) U :=
      hi.mul (DoubleNull.contDiffOn_partialU hr2 hU)
    have hfv : ContDiffOn ℝ 1 (fun q => (Ω q)⁻¹ * partialV U r q) U :=
      hi.mul (DoubleNull.contDiffOn_partialV hr2 hU)
    have efu : partialU S (fun q => (Ω q)⁻¹ * partialU S r q) p =
        partialU U (fun q => (Ω q)⁻¹ * partialU U r q) p := by
      rw [DoubleNull.partialU_congr
        (show EqOn (fun q => (Ω q)⁻¹ * partialU S r q)
          (fun q => (Ω q)⁻¹ * partialU U r q) S from
          fun q hq => by dsimp only; rw [eU hr2 hq]) hp]
      exact Model2.partialU_subset hSU hSd hp
        (hfu.differentiableOn one_ne_zero p (hSU hp))
    have efv : partialV S (fun q => (Ω q)⁻¹ * partialV S r q) p =
        partialV U (fun q => (Ω q)⁻¹ * partialV U r q) p := by
      rw [DoubleNull.partialV_congr
        (show EqOn (fun q => (Ω q)⁻¹ * partialV S r q)
          (fun q => (Ω q)⁻¹ * partialV U r q) S from
          fun q hq => by dsimp only; rw [eV hr2 hq]) hp]
      exact Model2.partialV_subset hSU hSd hp
        (hfv.differentiableOn one_ne_zero p (hSU hp))
    have he := hS.2.2.2.2.2.2 p hp
    rw [eUV hφ2,eUV hr2,eUV hl2,eU hr2 hp,eV hr2 hp,
      eU hφ2 hp,eV hφ2 hp,efu,efv] at he
    exact he
  intro p hp
  rcases hp with hp | hp
  · exact patch h1 subset_union_left hp
  · exact patch h2 subset_union_right hp

/-- Graph node B0-SOL: source fields may be
replaced by their piecewise glued representatives before applying equation
pasting. Only equality on each source domain is used. -/
theorem glue_solution_of_field_agreement {D1 D2 : Set (ℝ × ℝ)} {Λ : ℝ}
    {Ω1 r1 φ1 Ω2 r2 φ2 Ω r φ : ℝ × ℝ → ℝ}
    (h1 : IsDoubleNullSolution 3 Λ D1 Ω1 r1 φ1)
    (h2 : IsDoubleNullSolution 3 Λ D2 Ω2 r2 φ2)
    (he1 : EqOn Ω Ω1 D1 ∧ EqOn r r1 D1 ∧ EqOn φ φ1 D1)
    (he2 : EqOn Ω Ω2 D2 ∧ EqOn r r2 D2 ∧ EqOn φ φ2 D2)
    (hΩ : ContDiffOn ℝ 3 Ω (D1 ∪ D2))
    (hr : ContDiffOn ℝ 4 r (D1 ∪ D2))
    (hφ : ContDiffOn ℝ 3 φ (D1 ∪ D2)) :
    IsDoubleNullSolution 3 Λ (D1 ∪ D2) Ω r φ :=
  glue_solution_of_regular_union
    (GarfProv.solution_congr he1.1 he1.2.1 he1.2.2 h1)
    (GarfProv.solution_congr he2.1 he2.2.1 he2.2.2 h2) hΩ hr hφ

end CriticalCollapse.B0ChainA
