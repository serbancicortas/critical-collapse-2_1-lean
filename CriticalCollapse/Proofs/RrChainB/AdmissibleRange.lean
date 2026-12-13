module

public import CriticalCollapse.Proofs.Elem.BN01

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set Elem

/-- Graph nodes RR-F1-D and RR-63-DC2-J (P63-65 §1.3): any fixed
positive auxiliary epsilon bound follows from the prescribed admissibility
`eps < eps1 uIn` after choosing the initial-time cutoff. The cutoff is
chosen before the cone and epsilon; the admissible epsilon range is unchanged. -/
theorem rr_admissibleRange {e : ℝ} (he : 0 < e) :
    ∃ U > 0, U ≤ 1/2 ∧ ∀ uIn eps : ℝ,
      uIn ∈ Ico (-U) 0 → 0 < eps → eps < eps1 uIn → eps < e := by
  let U := min (1/2 : ℝ) (-uEps e/2)
  have hue : uEps e < 0 := uEps_neg he
  have hU : 0 < U := lt_min (by norm_num) (by linarith)
  refine ⟨U,hU,min_le_left _ _,?_⟩
  intro uIn eps hu heps heps1
  have hhalf : U ≤ 1/2 := min_le_left _ _
  have hbound : U ≤ -uEps e/2 := min_le_right _ _
  have hu1 : -1 < uIn := by linarith only [hu.1,hhalf]
  have hbetween := (bn01_between_iff hu.2 hu1 heps).mpr heps1
  have hueu : uEps e < uIn := by linarith only [hu.1,hbound,hue]
  by_contra h
  have hele : e ≤ eps := le_of_not_gt h
  rcases hele.eq_or_lt with heq | hlt
  · subst eps
    linarith only [hbetween.1,hueu]
  · have hanti := bn01_strictAntiOn he heps hlt
    linarith only [hanti,hbetween.1,hueu]

end CriticalCollapse.RrChainB
