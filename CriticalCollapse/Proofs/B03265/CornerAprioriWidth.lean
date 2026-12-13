module

public import CriticalCollapse.Proofs.B03265.CornerWidth

@[expose] public section
namespace CriticalCollapse.B03265
open Set

/-- Graph node BNC09-03, data-scope width choice: one positive width, chosen before the rectangle
and solution, enforces all four improving-estimate smallness conditions
uniformly under N≤4K, while respecting both the source outer width
and the independently supplied AXC uniqueness cutoff. -/
theorem bnc0903_uniform_apriori_width (Λ B K η0 ηu : ℝ)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hη0 : 0 < η0) (hηu : 0 < ηu) :
    let O := Real.exp (B+1)
    let F := 9*B
    let H := B+1+F^2+|Λ| *O/2
    let T := 17*(B+8*H*F)
    let J := 2*F*T+|Λ|/2*O*(B+1)
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ η0 ∧ δ ≤ ηu ∧
      ∀ s ∈ Icc 0 δ, ∀ N ∈ Icc 0 (4*K),
        s ≤ 1 ∧ N*s ≤ 27/2000 ∧ s*(F^2+|Λ| *O/2) ≤ 1 ∧ s*J ≤ 1 := by
  intro O F H T J
  let A := F^2+|Λ| *O/2
  have hO : 0 < O := Real.exp_pos _
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  let δ := min η0 (min ηu (min 1 (min ((27/2000:ℝ)/(4*K+1))
    (min (1/(A+1)) (1/(J+1))))))
  have hδ : 0 < δ := by
    dsimp only [δ]
    refine lt_min hη0 (lt_min hηu (lt_min (by norm_num) (lt_min ?_ (lt_min ?_ ?_)))) <;> positivity
  refine ⟨δ,hδ,min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),?_⟩
  intro s hs N hN
  have h1 : s ≤ 1 := hs.2.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hNs : s ≤ (27/2000:ℝ)/(4*K+1) := hs.2.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hAs : s ≤ 1/(A+1) := hs.2.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))))
  have hJs : s ≤ 1/(J+1) := hs.2.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))))
  have hn := (le_div_iff₀ (show 0 < 4*K+1 by positivity)).mp hNs
  have ha := (le_div_iff₀ (show 0 < A+1 by positivity)).mp hAs
  have hj := (le_div_iff₀ (show 0 < J+1 by positivity)).mp hJs
  refine ⟨h1,?_,?_,?_⟩
  · have hh := mul_le_mul_of_nonneg_right hN.2 hs.1
    nlinarith
  · change s*A ≤ 1
    nlinarith [hs.1]
  · nlinarith [hs.1]

end CriticalCollapse.B03265
