module

public import CriticalCollapse.Proofs.Remainder.JetLipschitz

@[expose] public section
namespace CriticalCollapse.Remainder

/-- The scale-free Bondi conversion expressions in EXTE-CLOSE §§5.2–5.3,
with the corrected scalar denominator from C3.
The input coordinates are r/x, rV/(xt), rVV/(xt²), Ω²x/t,
φV/t, φVV/t², x nφ and gammabar, where t=x^(c²+1).
The eight outputs are the normalized gamma jets of orders 0,1,2,
gammabar jets of orders 1,2, scalar jets of orders 1,2, and d_r nφ.
This is a numeric jet conversion, not a proposition bundling estimates. -/
noncomputable def bondiJetMap (L : ℝ) (z : Fin 8 → ℝ) : Fin 8 → ℝ :=
  ![z 3/z 1,
    (z 3/z 1)*z 0*(z 4/z 1)^2,
    (z 3/z 1)*(z 0)^2*(z 4/z 1)^4+(z 3/z 1)*(z 4/z 1)^2+
      2*(z 3/z 1)*z 0*(z 4/z 1)*(z 5/(z 1)^2-z 2*z 4/(z 1)^3),
    L*z 0*(z 3/z 1),
    L*(z 3/z 1+z 0*((z 3/z 1)*z 0*(z 4/z 1)^2)),
    z 4/z 1,
    z 5/(z 1)^2-z 2*z 4/(z 1)^3,
    (z 7*(z 4/z 1)/2-z 6)/(2*z 0)]

/-- EXT-BD2, EXTE-CLOSE §§5.2–5.3: all eight normalized rational
Bondi expressions are bounded and Lipschitz with one uniform constant.
There is no small-relative-error assumption on either radius. -/
theorem bondiJetMap_bounds {C L : ℝ} (hC : 0 < C) :
    ∃ K > 0, ∀ z z' : Fin 8 → ℝ,
      (∀ i, |z i| ≤ C) → (∀ i, |z' i| ≤ C) →
      C⁻¹ ≤ z 0 → C⁻¹ ≤ z 1 → C⁻¹ ≤ z' 0 → C⁻¹ ≤ z' 1 →
      ∀ d ≥ 0, (∀ i, |z' i-z i| ≤ d) →
      (∀ j, |bondiJetMap L z j| ≤ K) ∧
      (∀ j, |bondiJetMap L z' j-bondiJetMap L z j| ≤ K*d) := by
  have hSmooth : ContDiffOn ℝ 1 (bondiJetMap L)
      {z : Fin 8 → ℝ | ∀ i ∈ ({0,1} : Finset (Fin 8)), 0 < z i} := by
    intro z hz
    have h0 : z 0 ≠ 0 := (hz 0 (by simp)).ne'
    have h1 : z 1 ≠ 0 := (hz 1 (by simp)).ne'
    have hc (i : Fin 8) : ContDiffWithinAt ℝ 1
        (fun w : Fin 8 → ℝ => w i) {z | ∀ i ∈ ({0,1} : Finset (Fin 8)), 0 < z i} z :=
      (contDiff_apply ℝ ℝ i).contDiffWithinAt
    have hγ := (hc 3).div (hc 1) h1
    have hp := (hc 4).div (hc 1) h1
    have hpp := ((hc 5).div ((hc 1).pow 2) (pow_ne_zero _ h1)).sub
      (((hc 2).mul (hc 4)).div ((hc 1).pow 3) (pow_ne_zero _ h1))
    have hconst (c : ℝ) : ContDiffWithinAt ℝ 1 (fun _ : Fin 8 → ℝ => c)
        {z | ∀ i ∈ ({0,1} : Finset (Fin 8)), 0 < z i} z := contDiffWithinAt_const
    apply contDiffWithinAt_pi.mpr
    intro j
    fin_cases j <;> dsimp [bondiJetMap]
    · exact hγ
    · exact (hγ.mul (hc 0)).mul (hp.pow 2)
    · exact (((hγ.mul ((hc 0).pow 2)).mul (hp.pow 4)).add (hγ.mul (hp.pow 2))).add
        (((((hconst 2).mul hγ).mul (hc 0)).mul hp).mul hpp)
    · exact ((hconst L).mul (hc 0)).mul hγ
    · exact (hconst L).mul (hγ.add ((hc 0).mul ((hγ.mul (hc 0)).mul (hp.pow 2))))
    · exact hp
    · exact hpp
    · exact ((((hc 7).mul hp).div_const 2).sub (hc 6)).div
        ((hconst 2).mul (hc 0)) (mul_ne_zero (by norm_num) h0)
  obtain ⟨K,hK,H⟩ := positive_jet_lipschitz hC ({0,1} : Finset (Fin 8))
    (bondiJetMap L) hSmooth
  refine ⟨K,hK,?_⟩
  intro z z' hz hz' hz0 hz1 hz'0 hz'1 d hd hdiff
  apply H z z' hz hz' _ _ d hd hdiff
  · intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hz0
    · exact hz1
  · intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hz'0
    · exact hz'1

end CriticalCollapse.Remainder
