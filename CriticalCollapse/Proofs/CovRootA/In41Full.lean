module

public import CriticalCollapse.Proofs.CovRootA.In41Restriction
public import CriticalCollapse.Section4.UCurve

@[expose] public section

namespace CriticalCollapse.CovRootA

open Set B0 Elem

/-- Graph node COV-RESTRICT-BG(b): the smooth Region II solution, its prescribed C1 characteristic data,
all six pure-V extension clauses and all listed IN41-c inequalities restrict with
unchanged C_I. The C-data and first-jet functions denote the fixed Prop. 3.1 data;
restriction selects no new solution or data. The source mixed derivatives are
written in the commuting smooth order V^(j-1)(U V). -/
theorem covRestrictBg_in41_of_inputs {n : ℕ} (hn : 4 ≤ n)
    {Λ C_I uIn u1 : ℝ} {Ω2 r φ ΩC rC φC : ℝ × ℝ → ℝ}
    {dΩC drC dφC : (ℝ × ℝ) → ((ℝ × ℝ) →L[ℝ] ℝ)}
    (hΛ : Λ < 0) (hu1 : uIn ≤ u1)
    (hB0IN41 :
      let D := toUV n '' regionII n Λ uIn
      let uC := fun V => uCurve (b0c n) Λ (b0vOfV n V)
      let dVa := fun p : ℝ × ℝ =>
        (n : ℝ) * |p.2| ^ (2 * n - 1) + (n : ℝ) * (4 : ℝ) ^ (-2 * b0c n ^ 2 - 1 / 2) *
          (|Λ| / (b0c n ^ 2 + 2)) * |p.2| ^ (2 * (n : ℝ) - 1 - 2 * (n : ℝ) * b0c n ^ 2) *
            |p.1| ^ (b0c n ^ 2 + 2)
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ D Ω2 r φ) ∧
      (∀ p ∈ toUV n '' curveC n Λ uIn,
        Ω2 p = ΩC p ∧ r p = rC p ∧ φ p = φC p ∧
        fderivWithin ℝ Ω2 D p = dΩC p ∧ fderivWithin ℝ r D p = drC p ∧
        fderivWithin ℝ φ D p = dφC p) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        Reg41Ext D (coneC0minus uIn) (reg41PureVWord D j φ) ∧
        Reg41Ext D (coneC0minus uIn) (reg41PureVWord D j (fun p => Real.log (Ω2 p)))) ∧
      ∀ p ∈ D,
      C_I⁻¹ * |p.1| ≤ r p ∧ r p ≤ C_I * |p.1| ∧
      C_I⁻¹ * (|p.1| ^ (b0c n ^ 2 + 2) + |p.2| ^ (2 * n - 1)) ≤ partialV D r p ∧
      partialV D r p ≤ C_I * (|p.1| ^ (b0c n ^ 2 + 2) + |p.2| ^ (2 * n - 1)) ∧
      C_I⁻¹ * |p.1| ^ (b0c n ^ 2) ≤ Ω2 p ∧ Ω2 p ≤ C_I * |p.1| ^ (b0c n ^ 2) ∧
      |partialU D φ p - b0c n / (|p.1|)| ≤ C_I * |p.1| ^ (1 - b0alpha n) ∧
      |partialV D φ p| ≤ C_I * (|p.2| ^ (n - 1) * |p.1| ^ (-(1 / 2 : ℝ)) +
        |p.1| ^ (b0c n ^ 2 + 1)) ∧
      |partialU D (partialV D φ) p| ≤
        C_I * (|p.2| ^ (n - 1) * |p.1| ^ (-(3 / 2 : ℝ)) + |p.1| ^ (b0c n ^ 2)) ∧
      |partialU D (fun q => Real.log (Ω2 q)) p| ≤ C_I * |p.1|⁻¹ ∧
      |partialV D (fun q => Real.log (Ω2 q)) p| ≤ C_I *
        (|p.1| ^ (b0c n ^ 2 + 1) + |p.2| ^ (n - 1) * |uC p.2| ^ (-(1 / 2 : ℝ))) ∧
      |(partialV D)^[2] r p| ≤ C_I * (|p.1| ^ (2 * b0c n ^ 2 + 3) +
        |p.1| ^ (b0c n ^ 2 + 2) * |p.2| ^ (n - 1) * |uC p.2| ^ (-(1 / 2 : ℝ)) +
        |p.2| ^ (2 * n - 2)) ∧
      |Real.sqrt (r p) * (partialV D)^[2] φ p| ≤
        C_I * (|p.2| ^ (n - 2) + |p.1| ^ (2 * b0c n ^ 2 + 5 / 2)) ∧
      |partialV D (partialU D (partialV D φ)) p| ≤
        C_I * (|p.1| ^ (-(3 / 2 : ℝ)) * |p.2| ^ (n - 2) +
          |p.1| ^ (2 * b0c n ^ 2 + 1)) ∧
      |partialU D (partialV D (fun q => Real.log (Ω2 q))) p| ≤
        C_I * (|p.1| ^ (b0c n ^ 2) + |p.2| ^ (n - 1) * |p.1| ^ (-(3 / 2 : ℝ))) ∧
      |(partialV D)^[2] (fun q => Real.log (Ω2 q)) p| ≤ C_I *
        (|p.1| ^ (2 * b0c n ^ 2 + 2) + |p.2| ^ (n - 2) * |uC p.2| ^ (-(1 / 2 : ℝ))) ∧
      |partialV D (partialU D (partialV D r)) p| ≤ C_I *
        (|p.1| ^ (2 * b0c n ^ 2 + 2) + |p.2| ^ (n - 1) *
          |uC p.2| ^ (-(1 / 2 : ℝ)) * |p.1| ^ (b0c n ^ 2 + 1)) ∧
      |(partialV D)^[3] r p| ≤ C_I * (|p.1| ^ (3 * b0c n ^ 2 + 4) +
        |p.1| ^ (b0c n ^ 2 + 2) * |p.2| ^ (n - 2) * |uC p.2| ^ (-(1 / 2 : ℝ)) +
        |p.2| ^ (2 * n - 3)) ∧
      |Real.sqrt (r p) * (partialV D)^[3] φ p| ≤ C_I *
        (|p.1| ^ (3 * b0c n ^ 2 + 7 / 2) + |p.2| ^ (n - 3) +
          |p.2| ^ (n - 2) * |uC p.2| ^ (-(1 / 2 : ℝ)) * |p.1| ^ (b0c n ^ 2 + 3 / 2)) ∧
      |(partialV D)^[3] (fun q => Real.log (Ω2 q)) p| ≤ C_I *
        (|p.1| ^ (3 * b0c n ^ 2 + 3) + |p.2| ^ (n - 2) * |uC p.2| ^ (-(1 / 2 : ℝ)) +
          |p.2| ^ (n - 3) * |p.1| ^ (-(1 / 2 : ℝ))) ∧
      |(partialV D)^[4] r p| ≤ C_I * (|p.1| ^ (4 * b0c n ^ 2 + 5) +
        |p.1| ^ (b0c n ^ 2 + 2) * |p.2| ^ (n - 2) * |uC p.2| ^ (-(1 / 2 : ℝ)) +
        |p.2| ^ (n - 3)) ∧
      |r p + p.1 / 2| ≤ C_I * |p.1| ^ (b0c n ^ 2 + 2) ∧
      |partialU D r p + 1 / 2| ≤ C_I * |p.1| ^ (2 : ℕ) ∧
      |partialV D r p - dVa p| ≤ C_I * |dVa p| * |p.1| ^ (2 - b0alpha n)) :
      let D := toUV n '' regionII n Λ u1
      let uC := fun V => uCurve (b0c n) Λ (b0vOfV n V)
      let dVa := fun p : ℝ × ℝ =>
        (n : ℝ) * |p.2| ^ (2 * n - 1) + (n : ℝ) * (4 : ℝ) ^ (-2 * b0c n ^ 2 - 1 / 2) *
          (|Λ| / (b0c n ^ 2 + 2)) * |p.2| ^ (2 * (n : ℝ) - 1 - 2 * (n : ℝ) * b0c n ^ 2) *
            |p.1| ^ (b0c n ^ 2 + 2)
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ D Ω2 r φ) ∧
      (∀ p ∈ toUV n '' curveC n Λ u1,
        Ω2 p = ΩC p ∧ r p = rC p ∧ φ p = φC p ∧
        fderivWithin ℝ Ω2 D p = dΩC p ∧ fderivWithin ℝ r D p = drC p ∧
        fderivWithin ℝ φ D p = dφC p) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        Reg41Ext D (coneC0minus u1) (reg41PureVWord D j φ) ∧
        Reg41Ext D (coneC0minus u1) (reg41PureVWord D j (fun p => Real.log (Ω2 p)))) ∧
      ∀ p ∈ D,
      C_I⁻¹ * |p.1| ≤ r p ∧ r p ≤ C_I * |p.1| ∧
      C_I⁻¹ * (|p.1| ^ (b0c n ^ 2 + 2) + |p.2| ^ (2 * n - 1)) ≤ partialV D r p ∧
      partialV D r p ≤ C_I * (|p.1| ^ (b0c n ^ 2 + 2) + |p.2| ^ (2 * n - 1)) ∧
      C_I⁻¹ * |p.1| ^ (b0c n ^ 2) ≤ Ω2 p ∧ Ω2 p ≤ C_I * |p.1| ^ (b0c n ^ 2) ∧
      |partialU D φ p - b0c n / (|p.1|)| ≤ C_I * |p.1| ^ (1 - b0alpha n) ∧
      |partialV D φ p| ≤ C_I * (|p.2| ^ (n - 1) * |p.1| ^ (-(1 / 2 : ℝ)) +
        |p.1| ^ (b0c n ^ 2 + 1)) ∧
      |partialU D (partialV D φ) p| ≤
        C_I * (|p.2| ^ (n - 1) * |p.1| ^ (-(3 / 2 : ℝ)) + |p.1| ^ (b0c n ^ 2)) ∧
      |partialU D (fun q => Real.log (Ω2 q)) p| ≤ C_I * |p.1|⁻¹ ∧
      |partialV D (fun q => Real.log (Ω2 q)) p| ≤ C_I *
        (|p.1| ^ (b0c n ^ 2 + 1) + |p.2| ^ (n - 1) * |uC p.2| ^ (-(1 / 2 : ℝ))) ∧
      |(partialV D)^[2] r p| ≤ C_I * (|p.1| ^ (2 * b0c n ^ 2 + 3) +
        |p.1| ^ (b0c n ^ 2 + 2) * |p.2| ^ (n - 1) * |uC p.2| ^ (-(1 / 2 : ℝ)) +
        |p.2| ^ (2 * n - 2)) ∧
      |Real.sqrt (r p) * (partialV D)^[2] φ p| ≤
        C_I * (|p.2| ^ (n - 2) + |p.1| ^ (2 * b0c n ^ 2 + 5 / 2)) ∧
      |partialV D (partialU D (partialV D φ)) p| ≤
        C_I * (|p.1| ^ (-(3 / 2 : ℝ)) * |p.2| ^ (n - 2) +
          |p.1| ^ (2 * b0c n ^ 2 + 1)) ∧
      |partialU D (partialV D (fun q => Real.log (Ω2 q))) p| ≤
        C_I * (|p.1| ^ (b0c n ^ 2) + |p.2| ^ (n - 1) * |p.1| ^ (-(3 / 2 : ℝ))) ∧
      |(partialV D)^[2] (fun q => Real.log (Ω2 q)) p| ≤ C_I *
        (|p.1| ^ (2 * b0c n ^ 2 + 2) + |p.2| ^ (n - 2) * |uC p.2| ^ (-(1 / 2 : ℝ))) ∧
      |partialV D (partialU D (partialV D r)) p| ≤ C_I *
        (|p.1| ^ (2 * b0c n ^ 2 + 2) + |p.2| ^ (n - 1) *
          |uC p.2| ^ (-(1 / 2 : ℝ)) * |p.1| ^ (b0c n ^ 2 + 1)) ∧
      |(partialV D)^[3] r p| ≤ C_I * (|p.1| ^ (3 * b0c n ^ 2 + 4) +
        |p.1| ^ (b0c n ^ 2 + 2) * |p.2| ^ (n - 2) * |uC p.2| ^ (-(1 / 2 : ℝ)) +
        |p.2| ^ (2 * n - 3)) ∧
      |Real.sqrt (r p) * (partialV D)^[3] φ p| ≤ C_I *
        (|p.1| ^ (3 * b0c n ^ 2 + 7 / 2) + |p.2| ^ (n - 3) +
          |p.2| ^ (n - 2) * |uC p.2| ^ (-(1 / 2 : ℝ)) * |p.1| ^ (b0c n ^ 2 + 3 / 2)) ∧
      |(partialV D)^[3] (fun q => Real.log (Ω2 q)) p| ≤ C_I *
        (|p.1| ^ (3 * b0c n ^ 2 + 3) + |p.2| ^ (n - 2) * |uC p.2| ^ (-(1 / 2 : ℝ)) +
          |p.2| ^ (n - 3) * |p.1| ^ (-(1 / 2 : ℝ))) ∧
      |(partialV D)^[4] r p| ≤ C_I * (|p.1| ^ (4 * b0c n ^ 2 + 5) +
        |p.1| ^ (b0c n ^ 2 + 2) * |p.2| ^ (n - 2) * |uC p.2| ^ (-(1 / 2 : ℝ)) +
        |p.2| ^ (n - 3)) ∧
      |r p + p.1 / 2| ≤ C_I * |p.1| ^ (b0c n ^ 2 + 2) ∧
      |partialU D r p + 1 / 2| ≤ C_I * |p.1| ^ (2 : ℕ) ∧
      |partialV D r p - dVa p| ≤ C_I * |dVa p| * |p.1| ^ (2 - b0alpha n) := by
  have hsub : toUV n '' regionII n Λ u1 ⊆ toUV n '' regionII n Λ uIn := by
    apply image_mono
    rw [regionII_restrict hu1]
    exact inter_subset_left
  have hcurve : toUV n '' curveC n Λ u1 ⊆ toUV n '' curveC n Λ uIn := by
    apply image_mono
    rw [curveC_restrict hu1]
    exact inter_subset_left
  have hcurveR : toUV n '' curveC n Λ u1 ⊆ toUV n '' regionII n Λ u1 := by
    apply image_mono
    intro p hp
    exact ⟨hp.1, hp.2.1, hp.2.2.ge, by rw [hp.2.2]; exact b0vC_neg n hΛ hp.2.1⟩
  have hD := (B0x287.s1Region_domain hn (uIn := uIn) hΛ).unique
  have hQ := (B0x287.s1Region_domain hn (uIn := u1) hΛ).unique
  obtain ⟨hs, hm, he, hb⟩ := hB0IN41
  obtain ⟨hs', he'⟩ := covRestrictBg_in41_qualitative hn hΛ hu1 ⟨hs, he⟩
  have hΩ := (hs 6 (by norm_num)).2.2.1
  have hr := (hs 6 (by norm_num)).2.2.2.1
  have hφ := (hs 6 (by norm_num)).2.2.2.2.1
  have hl : ContDiffOn ℝ 6 (fun p => Real.log (Ω2 p))
      (toUV n '' regionII n Λ uIn) :=
    hΩ.log (fun p hp => ((hs 6 (by norm_num)).2.2.2.2.2.1 p hp).ne')
  have hU : ∀ {f : ℝ × ℝ → ℝ},
      ContDiffOn ℝ 6 f (toUV n '' regionII n Λ uIn) →
      EqOn (partialU (toUV n '' regionII n Λ u1) f)
        (partialU (toUV n '' regionII n Λ uIn) f) (toUV n '' regionII n Λ u1) := by
    intro f hf p hp
    exact Model2.partialU_subset hsub hQ hp
      (hf.differentiableOn (by norm_num) p (hsub hp))
  have hV : ∀ {N : ℕ} {f : ℝ × ℝ → ℝ},
      ContDiffOn ℝ N f (toUV n '' regionII n Λ uIn) → ∀ j : ℕ, j ≤ N →
      EqOn ((partialV (toUV n '' regionII n Λ u1))^[j] f)
        ((partialV (toUV n '' regionII n Λ uIn))^[j] f) (toUV n '' regionII n Λ u1) :=
    fun hf j hj => iteratePartialV_subset hsub hD hQ j (hf.of_le (by exact_mod_cast hj))
  have hUV : ∀ {f : ℝ × ℝ → ℝ},
      ContDiffOn ℝ 6 f (toUV n '' regionII n Λ uIn) → ∀ j : ℕ, j ≤ 1 →
      EqOn ((partialV (toUV n '' regionII n Λ u1))^[j]
        (partialU (toUV n '' regionII n Λ u1) (partialV (toUV n '' regionII n Λ u1) f)))
        ((partialV (toUV n '' regionII n Λ uIn))^[j]
        (partialU (toUV n '' regionII n Λ uIn) (partialV (toUV n '' regionII n Λ uIn) f)))
        (toUV n '' regionII n Λ u1) := by
    intro f hf j hj
    have hv : ContDiffOn ℝ 5 (partialV (toUV n '' regionII n Λ uIn) f)
        (toUV n '' regionII n Λ uIn) := DoubleNull.contDiffOn_partialV hf hD
    have huv : ContDiffOn ℝ 4
        (partialU (toUV n '' regionII n Λ uIn) (partialV (toUV n '' regionII n Λ uIn) f))
        (toUV n '' regionII n Λ uIn) := DoubleNull.contDiffOn_partialU hv hD
    exact mixedIteratePartialV_subset hsub hD hQ j (hf.of_le (by norm_num))
      (huv.of_le (by exact_mod_cast (show j ≤ 4 by omega)))
  dsimp only
  refine ⟨hs', ?_, he', ?_⟩
  · intro p hp
    have hpR := hcurveR hp
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hm p (hcurve hp)
    exact ⟨h1,h2,h3,
      (fderivWithin_subset hsub (hQ p hpR) (hΩ.differentiableOn (by norm_num) p (hsub hpR))).trans h4,
      (fderivWithin_subset hsub (hQ p hpR) (hr.differentiableOn (by norm_num) p (hsub hpR))).trans h5,
      (fderivWithin_subset hsub (hQ p hpR) (hφ.differentiableOn (by norm_num) p (hsub hpR))).trans h6⟩
  · intro p hp
    have huφ := hU hφ hp
    have hul := hU hl hp
    have hur := hU (hr.of_le (by norm_num)) hp
    have hvφ1 := hV hφ 1 (by norm_num) hp
    have hvφ2 := hV hφ 2 (by norm_num) hp
    have hvφ3 := hV hφ 3 (by norm_num) hp
    have hvl1 := hV hl 1 (by norm_num) hp
    have hvl2 := hV hl 2 (by norm_num) hp
    have hvl3 := hV hl 3 (by norm_num) hp
    have hvr1 := hV hr 1 (by norm_num) hp
    have hvr2 := hV hr 2 (by norm_num) hp
    have hvr3 := hV hr 3 (by norm_num) hp
    have hvr4 := hV hr 4 (by norm_num) hp
    have huvφ0 := hUV hφ 0 (by norm_num) hp
    have huvφ1 := hUV hφ 1 (by norm_num) hp
    have huvl0 := hUV hl 0 (by norm_num) hp
    have huvr1 := hUV (hr.of_le (by norm_num)) 1 (by norm_num) hp
    simp only [Function.iterate_zero, Function.iterate_one, id_eq] at hvφ1 hvl1 hvr1 huvφ0 huvφ1 huvl0 huvr1
    simp only [huφ, hul, hur, hvφ1, hvφ2, hvφ3, hvl1, hvl2, hvl3,
      hvr1, hvr2, hvr3, hvr4, huvφ0, huvφ1, huvl0, huvr1]
    exact hb p (hsub hp)

end CriticalCollapse.CovRootA
