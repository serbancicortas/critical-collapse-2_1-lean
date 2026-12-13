module

public import CriticalCollapse.Proofs.GarfProv.Bridge

@[expose] public section

namespace CriticalCollapse.GarfProv

open Set GarfExact DoubleNull

/-- Graph node P:garfinkle-approximation-proposition#bounds-from-explicit-formulas
(arXiv v1 L.1083-1091; GARF-CLOSE L270-L304): the frozen eight bounds with exactly
the general-real-parameter constants in Remark 3.1. -/
theorem garfinkleBounds_proof (c : ℝ) :
    let D := garfinkleDomain
    let φG := garfinklePhi c
    let lΩG : ℝ × ℝ → ℝ := fun q => Real.log (garfinkleOmega2 c q)
    ∀ p ∈ D,
      |partialU D φG p| ≤ |c| * |p.1| ^ (-1 : ℝ) ∧
      |partialV D φG p| ≤ |c| * |p.1 * p.2| ^ (-(1 / 2) : ℝ) ∧
      |partialU D (partialV D φG) p| ≤ |c| * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ (-(1 / 2) : ℝ)) ∧
      |partialV D (partialV D φG) p| ≤ |c| * (|p.1| ^ (-(1 / 2) : ℝ) * |p.2| ^ (-(3 / 2) : ℝ)) ∧
      |partialU D (partialV D (partialV D φG)) p| ≤ |c| * |p.1 * p.2| ^ (-(3 / 2) : ℝ) ∧
      |partialV D (partialV D (partialV D φG)) p| ≤
        |c| * (|p.1| ^ (-(1 / 2) : ℝ) * |p.2| ^ (-(5 / 2) : ℝ)) ∧
      |partialV D lΩG p| ≤ c ^ 2 * |p.2| ^ (-1 : ℝ) ∧
      |partialV D (partialV D lΩG) p| ≤ c ^ 2 * |p.2| ^ (-2 : ℝ)  := by
  simp only [domain_eq]
  intro p hp
  have hF := phi_eq c
  have hV := eqOn_partialV hF
  have hVV := eqOn_partialV hV
  have hL : EqOn (fun q => Real.log (garfinkleOmega2 c q))
      (fun q => Real.log (lapse c q)) D0 := fun q hq => congrArg Real.log (lapse_eq c hq)
  rw [eqOn_partialU hF hp, hV hp, eqOn_partialU hV hp, hVV hp,
    eqOn_partialU hVV hp, eqOn_partialV hVV hp,
    eqOn_partialV hL hp, eqOn_partialV (eqOn_partialV hL) hp]
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := GarfEight.garfEight_weightedBounds c hp
  norm_num at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  have hhalf : |c| / 2 ≤ |c| := by nlinarith [abs_nonneg c]
  have hquarter : |c| / 4 ≤ |c| := by nlinarith [abs_nonneg c]
  have hthree : 3 * |c| / 4 ≤ |c| := by nlinarith [abs_nonneg c]
  refine ⟨h1,h2,?_,?_,?_,?_,h7,h8⟩
  · exact h3.trans (mul_le_mul_of_nonneg_right hhalf (by positivity))
  · exact h4.trans (mul_le_mul_of_nonneg_right hhalf (by positivity))
  · exact h5.trans (mul_le_mul_of_nonneg_right hquarter (by positivity))
  · exact h6.trans (mul_le_mul_of_nonneg_right hthree (by positivity))

end CriticalCollapse.GarfProv
