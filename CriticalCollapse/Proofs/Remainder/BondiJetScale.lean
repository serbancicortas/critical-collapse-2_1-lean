module

public import CriticalCollapse.Proofs.Remainder.BondiJetMap

@[expose] public section
namespace CriticalCollapse.Remainder

/-- EXT-BD2, EXTE-CLOSE §§5.2–5.3: the normalized Bondi jet map
has precisely the source weights. The outgoing scale t cancels from
every radial derivative. The two source radii may be different. -/
theorem bondiJetMap_scaling {x t L : ℝ} (hx : x ≠ 0) (ht : t ≠ 0)
    (z : Fin 8 → ℝ) :
    let s : Fin 8 → ℝ := ![x,x*t,x*t^2,t/x,t,t^2,1/x,1]
    let a : Fin 8 → ℝ := ![x^2,x^3,x^4,x,x^2,x,x^2,x^2]
    ∀ j, bondiJetMap L (fun i => s i*z i) j = bondiJetMap L z j/a j := by
  intro s a j
  fin_cases j <;> dsimp [bondiJetMap,s,a] <;>
    field_simp [hx,ht]

/-- EXT-BD2, EXTE-CLOSE §§5.2–5.3: a normalized jet error gives
all eight correctly weighted conversion errors, with one constant
chosen before the scale, both jets, epsilon and error size. The scalar
comparison factor is retained separately from the metric comparison. -/
theorem bondiJetMap_weighted_differences {C L : ℝ} (hC : 0 < C) :
    ∃ K > 0, ∀ x t : ℝ, 0 < x → 0 < t →
      ∀ z z' : Fin 8 → ℝ,
      (∀ i, |z i| ≤ C) → (∀ i, |z' i| ≤ C) →
      C⁻¹ ≤ z 0 → C⁻¹ ≤ z 1 → C⁻¹ ≤ z' 0 → C⁻¹ ≤ z' 1 →
      ∀ ε w D : ℝ, 0 ≤ ε → ε ≤ w → 0 ≤ D →
      (∀ i, |z' i-z i| ≤ D*w) →
      let s : Fin 8 → ℝ := ![x,x*t,x*t^2,t/x,t,t^2,1/x,1]
      let a : Fin 8 → ℝ := ![x^2,x^3,x^4,x,x^2,x,x^2,x^2]
      (∀ j, |bondiJetMap L (fun i => s i*z' i) j-
        bondiJetMap L (fun i => s i*z i) j| ≤ K*D*w/a j) ∧
      (∀ j, |bondiJetMap L (fun i => s i*z' i) j-
        (1-ε)*bondiJetMap L (fun i => s i*z i) j| ≤ K*(D+1)*w/a j) := by
  obtain ⟨K,hK,H⟩ := bondiJetMap_bounds (L := L) hC
  refine ⟨K,hK,?_⟩
  intro x t hx ht z z' hz hz' hz0 hz1 hz'0 hz'1 ε w D hε hεw hD hdiff s a
  have hw : 0 ≤ w := hε.trans hεw
  obtain ⟨hb,hd⟩ := H z z' hz hz' hz0 hz1 hz'0 hz'1 (D*w) (mul_nonneg hD hw) hdiff
  have ha (j : Fin 8) : 0 < a j := by
    fin_cases j <;> dsimp [a] <;> positivity
  have hscale := bondiJetMap_scaling (L := L) hx.ne' ht.ne'
  have herr (j : Fin 8) :
      |bondiJetMap L z' j-(1-ε)*bondiJetMap L z j| ≤ K*(D+1)*w := by
    have he : bondiJetMap L z' j-(1-ε)*bondiJetMap L z j =
        (bondiJetMap L z' j-bondiJetMap L z j)+ε*bondiJetMap L z j := by ring
    rw [he]
    calc
      _ ≤ |bondiJetMap L z' j-bondiJetMap L z j|+|ε*bondiJetMap L z j| := abs_add_le _ _
      _ ≤ K*(D*w)+ε*K := by
        apply add_le_add (hd j)
        rw [abs_mul,abs_of_nonneg hε]
        exact mul_le_mul_of_nonneg_left (hb j) hε
      _ ≤ K*(D+1)*w := by nlinarith [mul_le_mul_of_nonneg_right hεw hK.le]
  constructor
  · intro j
    rw [hscale z' j,hscale z j,← sub_div,abs_div,abs_of_pos (ha j)]
    exact (div_le_div_of_nonneg_right (hd j) (ha j).le).trans_eq (by ring)
  · intro j
    rw [hscale z' j,hscale z j,← mul_div_assoc,← sub_div,abs_div,abs_of_pos (ha j)]
    exact div_le_div_of_nonneg_right (herr j) (ha j).le

end CriticalCollapse.Remainder
