module

public import CriticalCollapse.Proofs.P51x289.Rows

@[expose] public section
namespace CriticalCollapse.P51x289
open Set

/-- Graph node P51E3-RPOS (P51-E3-ROWS L142–148): the full open BASE
conclusion is explicit. Its H5,H6 rows give all three collar bounds with
the exact source U_r threshold; no positive-radius premise is added. -/
theorem p51e3Rpos_of_inputs (n k : ℕ) (κ C_B uIn V₀ : ℝ) (hC_B : 1 ≤ C_B)
    (hcut : |uIn| ≤ min (1/2) ((4*C_B)^(-(1/(Elem.b0c n^2+1)))))
    (Ω2 r φ : ℝ × ℝ → ℝ) :
    let D := exterior uIn V₀
    let w := Elem.b0c n^2+1
    (hP51E3Base : ∀ p ∈ D,
      (C_B⁻¹*|Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C_B*|Real.log (-p.1)|) ∧
      (C_B⁻¹*|p.1|⁻¹ ≤ |partialU D φ p| ∧ |partialU D φ p| ≤ C_B*|p.1|⁻¹) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] φ) p| ≤ C_B*|p.1|^((j:ℝ)*w)) ∧
      |r p+p.1/2| ≤ C_B*|p.1|^(w+1) ∧
      |partialU D r p+1/2| ≤ C_B*|p.1|^w ∧
      |partialV D r p-(κ/2)*|p.1|^(w+1)| ≤ C_B*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      (∀ i : ℕ, i ≤ k+1 → |((partialV D)^[i] r) p| ≤ C_B*|p.1|^((i:ℝ)*w+1)) ∧
      (C_B⁻¹*|p.1|^(w-1) ≤ Ω2 p ∧ Ω2 p ≤ C_B*|p.1|^(w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun q => Real.log (Ω2 q))) p| ≤ C_B*|p.1|^((j:ℝ)*w)))  →
    ∀ p ∈ D, |p.1|/4 ≤ r p ∧ |partialU D r p| ≤ 3/4 ∧ |r p| ≤ |p.1| := by
  dsimp only
  intro hBase p hp
  have hu : p.1 < 0 := hp.1.2
  have huIn : uIn < 0 := hp.1.1.trans_lt hu
  have hle : |p.1| ≤ |uIn| := by
    rw [abs_of_neg hu,abs_of_neg huIn]
    linarith [hp.1.1]
  have hquarter := p51e3Rpos_cutoff (show 0 < C_B by linarith)
    (show 0 < Elem.b0c n^2+1 by positivity) (abs_nonneg p.1)
    (hle.trans (hcut.trans (min_le_right _ _)))
  obtain ⟨_h1,_h2,_h3,h5,h6,_⟩ := hBase p hp
  exact p51e3Rpos_pointwise hu h5 h6 hquarter

end CriticalCollapse.P51x289
