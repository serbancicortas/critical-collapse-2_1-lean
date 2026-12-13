module

public import CriticalCollapse.Proofs.Trans.H4Commuted
public import CriticalCollapse.Proofs.Ria279.OpenRestrictionSix

@[expose] public section
namespace CriticalCollapse.Phia285

open Set DoubleNull

/-- Graph node `R1F-T`, calculus for (d) and (e)
( L.259–260): the first three outgoing
square-root and inverse-square-root derivatives at an off-centre point.
The localization keeps all regularity within the source domain. -/
theorem r1fT_rootIdentities {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D)
    (hpos : ∀ q ∈ D, q.1 < q.2 → 0 < r q) {p : ℝ × ℝ}
    (hp : p ∈ D) (hplt : p.1 < p.2) :
    let z := (Real.sqrt (r p))⁻¹
    let v₁ := partialV D r p
    let v₂ := partialV D (partialV D r) p
    let v₃ := partialV D (partialV D (partialV D r)) p
    partialV D (fun q => (Real.sqrt (r q))⁻¹) p = -(1 / 2) * v₁ * z ^ 3 ∧
    partialV D (partialV D (fun q => (Real.sqrt (r q))⁻¹)) p =
      -(1 / 2) * v₂ * z ^ 3 + (3 / 4) * v₁ ^ 2 * z ^ 5 ∧
    partialV D (partialV D (partialV D (fun q => (Real.sqrt (r q))⁻¹))) p =
      -(1 / 2) * v₃ * z ^ 3 + (9 / 4) * v₁ * v₂ * z ^ 5 - (15 / 8) * v₁ ^ 3 * z ^ 7 ∧
    partialV D (fun q => Real.sqrt (r q)) p = (1 / 2) * v₁ * z ∧
    partialV D (partialV D (fun q => Real.sqrt (r q))) p =
      (1 / 2) * v₂ * z - (1 / 4) * v₁ ^ 2 * z ^ 3 ∧
    partialV D (partialV D (partialV D (fun q => Real.sqrt (r q)))) p =
      (1 / 2) * v₃ * z - (3 / 4) * v₁ * v₂ * z ^ 3 + (3 / 8) * v₁ ^ 3 * z ^ 5 := by
  intro z v₁ v₂ v₃
  let O : Set (ℝ × ℝ) := {q | q.1 < q.2}
  let Q := D ∩ O
  have hO : IsOpen O := isOpen_lt continuous_fst continuous_snd
  have hpQ : p ∈ Q := ⟨hp, hplt⟩
  have hQD : Q ⊆ D := inter_subset_left
  have hQ : UniqueDiffOn ℝ Q := hD.inter hO
  have hrQ : ContDiffOn ℝ 3 r Q := hr.mono hQD
  have hrpos : ∀ q ∈ Q, 0 < r q := fun q hq => hpos q hq.1 hq.2
  have er1 : partialV Q r p = v₁ := (Ria279.partials_inter_open6 hO hplt r).2
  have er2 : partialV Q (partialV Q r) p = v₂ := by
    simpa using Ria279.iteratedV_inter_open6 (D := D) hO r 2 hpQ
  have er3 : partialV Q (partialV Q (partialV Q r)) p = v₃ := by
    simpa using Ria279.iteratedV_inter_open6 (D := D) hO r 3 hpQ
  have hz1 := Trans.h4c_root1 hQ (hrQ.of_le (by norm_num)) hrpos hpQ
  have hz2 := Trans.h4c_root2 hQ (hrQ.of_le (by norm_num)) hrpos hpQ
  have hz3 := Trans.h4c_root3 hQ hrQ hrpos hpQ
  rw [er1] at hz1
  dsimp only at hz2
  rw [er1, er2] at hz2
  rw [er1, er2, er3] at hz3
  have e1 : partialV D (fun q => (Real.sqrt (r q))⁻¹) p = -(1 / 2) * v₁ * z ^ 3 := by
    rw [← (Ria279.partials_inter_open6 (D := D) hO hplt _).2]
    exact hz1
  have e2 : partialV D (partialV D (fun q => (Real.sqrt (r q))⁻¹)) p =
      -(1 / 2) * v₂ * z ^ 3 + (3 / 4) * v₁ ^ 2 * z ^ 5 := by
    have he := Ria279.iteratedV_inter_open6 (D := D) hO (fun q => (Real.sqrt (r q))⁻¹) 2 hpQ
    simpa [z] using he.symm.trans hz2
  have e3 : partialV D (partialV D (partialV D (fun q => (Real.sqrt (r q))⁻¹))) p =
      -(1 / 2) * v₃ * z ^ 3 + (9 / 4) * v₁ * v₂ * z ^ 5 - (15 / 8) * v₁ ^ 3 * z ^ 7 := by
    have he := Ria279.iteratedV_inter_open6 (D := D) hO (fun q => (Real.sqrt (r q))⁻¹) 3 hpQ
    simpa [z] using he.symm.trans hz3
  refine ⟨e1, e2, e3, ?_, ?_, ?_⟩
  all_goals
    have hsqrt : EqOn (fun q => Real.sqrt (r q)) (fun q => r q * (Real.sqrt (r q))⁻¹) Q := by
      intro q hq
      have hs := Real.sqrt_pos.2 (hrpos q hq)
      have hsq := Real.sq_sqrt (hrpos q hq).le
      change Real.sqrt (r q) = r q * (Real.sqrt (r q))⁻¹
      calc
        Real.sqrt (r q) = (Real.sqrt (r q)) ^ 2 * (Real.sqrt (r q))⁻¹ := by field_simp
        _ = _ := by rw [hsq]
    have hzCD : ContDiffOn ℝ 3 (fun q => (Real.sqrt (r q))⁻¹) Q := Trans.h4c_root_cd hrQ hrpos
    have hsq := Real.sq_sqrt (hrpos p hpQ).le
    have hne : Real.sqrt (r p) ≠ 0 := (Real.sqrt_pos.2 (hrpos p hpQ)).ne'
  · have he := Calc.iterate_partialV_congr 1 hsqrt hpQ
    have hloc := Ria279.iteratedV_inter_open6 (D := D) hO (fun q => Real.sqrt (r q)) 1 hpQ
    change partialV Q (fun q => Real.sqrt (r q)) p = _ at he
    change partialV Q (fun q => Real.sqrt (r q)) p = _ at hloc
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at he hloc
    rw [← hloc, he, Trans.h4c_leib1 hQ (by norm_num : 1 ≤ 3) hrQ hzCD hpQ]
    dsimp only
    rw [er1, hz1]
    dsimp [z]
    generalize ht : Real.sqrt (r p) = t
    have htne : t ≠ 0 := by rw [← ht]; exact hne
    have hsq' : t ^ 2 = r p := by rw [← ht]; exact hsq
    rw [← hsq']
    field_simp
    ring
  · have he := Calc.iterate_partialV_congr 2 hsqrt hpQ
    have hloc := Ria279.iteratedV_inter_open6 (D := D) hO (fun q => Real.sqrt (r q)) 2 hpQ
    change partialV Q (partialV Q (fun q => Real.sqrt (r q))) p = _ at he hloc
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at he hloc
    rw [← hloc, he, Trans.h4c_leib2 hQ (by norm_num : 2 ≤ 3) hrQ hzCD hpQ]
    dsimp only
    rw [er1, er2, hz1, hz2]
    dsimp [z]
    generalize ht : Real.sqrt (r p) = t
    have htne : t ≠ 0 := by rw [← ht]; exact hne
    have hsq' : t ^ 2 = r p := by rw [← ht]; exact hsq
    rw [← hsq']
    field_simp
    ring
  · have he := Calc.iterate_partialV_congr 3 hsqrt hpQ
    have hloc := Ria279.iteratedV_inter_open6 (D := D) hO (fun q => Real.sqrt (r q)) 3 hpQ
    change partialV Q (partialV Q (partialV Q (fun q => Real.sqrt (r q)))) p = _ at he hloc
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at he hloc
    rw [← hloc, he, Trans.h4c_leib3 hQ (by norm_num : 3 ≤ 3) hrQ hzCD hpQ]
    dsimp only
    rw [er1, er2, er3, hz1, hz2, hz3]
    dsimp [z]
    generalize ht : Real.sqrt (r p) = t
    have htne : t ≠ 0 := by rw [← ht]; exact hne
    have hsq' : t ^ 2 = r p := by rw [← ht]; exact hsq
    rw [← hsq']
    field_simp
    ring

end CriticalCollapse.Phia285
