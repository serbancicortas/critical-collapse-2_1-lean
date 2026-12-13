module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.Ri211

/-- Graph node RIA-ES: the exact final absorption,
including the sharper (8B/5)^2 bound and the stated 4B^2 bound. This is an
intermediate algebraic lemma, not a substitute for the weighted energy estimate. -/
theorem riaEs_absorption {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (h : M ≤ (3/8)*M+B*Real.sqrt M) :
    M ≤ ((8/5)*B)^2 ∧ M ≤ 4*B^2 := by
  have hs := Real.sq_sqrt hM
  have hp := Real.sqrt_nonneg M
  have hx : Real.sqrt M ≤ (8/5)*B := by
    by_contra hh
    have ht : (8/5)*B < Real.sqrt M := lt_of_not_ge hh
    have hm := mul_pos (show 0 < Real.sqrt M by linarith)
      (show 0 < 5*Real.sqrt M-8*B by linarith)
    nlinarith only [h,hs,hm]
  have hh := mul_nonneg (show 0 ≤ (8/5)*B-Real.sqrt M by linarith)
    (show 0 ≤ (8/5)*B+Real.sqrt M by positivity)
  constructor <;> nlinarith only [hh,hs,sq_nonneg B]

/-- Graph node RIA-ES: taking the genuine bounded
supremum of the normalized fluxes preserves the absorption inequality. The
estimate on individual fluxes is kept explicit as a remaining analytic input. -/
theorem riaEs_supremum_absorption {S : Set ℝ} {B : ℝ}
    (hne : S.Nonempty) (hbd : BddAbove S) (hpos : ∀ x ∈ S, 0 ≤ x)
    (hB : 0 ≤ B)
    (h : ∀ x ∈ S, x ≤ (3/8)*sSup S+B*Real.sqrt (sSup S)) :
    sSup S ≤ ((8/5)*B)^2 ∧ sSup S ≤ 4*B^2 := by
  have hM : 0 ≤ sSup S := by
    obtain ⟨x,hx⟩ := hne
    exact (hpos x hx).trans (le_csSup hbd hx)
  exact riaEs_absorption hM hB (csSup_le hne h)

end CriticalCollapse.Ri211
