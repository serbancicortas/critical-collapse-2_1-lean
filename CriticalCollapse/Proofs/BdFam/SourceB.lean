module

public import CriticalCollapse.Proofs.BdFam.KFamilies

@[expose] public section

namespace CriticalCollapse.BdFam.Source

open Set

/-- Graph node BD-B (P65-BONDI-DIFFS L.154), uniform source form.
One C8 is chosen before the index containing epsilon and the initial cone;
the complete BD-AT0 family bound then gives every small-U difference. -/
theorem bdB_of_inputs {J : Type*} {I : J → Set ℝ}
    {D De : J → Set (ℝ × ℝ)}
    {Omega2 r phi Omega2e re phie : J → ℝ × ℝ → ℝ}
    {eta : ℝ} {eps : J → ℝ}
    (hu : ∀ j u, u ∈ I j → u < 0)
    (heps : ∀ j, 0 ≤ eps j ∧ eps j ≤ 1)
    (hBDAt0 : ∃ C8 : ℝ, 0 < C8 ∧ ∀ j u, u ∈ I j → ∀ q : KFamily,
      |q.value (De j) (Omega2e j) (re j) (phie j) (u, 0)| +
      |q.value (D j) (Omega2 j) (r j) (phi j) (u, 0)| ≤ C8 * |u| ^ (-q.weight)) :
    ∃ C8 : ℝ, 0 < C8 ∧ ∀ j u, u ∈ I j → |u| ^ eta ≤ eps j / C8 →
      ∀ q : KFamily,
        |q.value (De j) (Omega2e j) (re j) (phie j) (u, 0) -
          q.scale (eps j) * q.value (D j) (Omega2 j) (r j) (phi j) (u, 0)| ≤
        eps j * |u| ^ (-q.weight - eta) := by
  obtain ⟨C8, hC8, hAt0⟩ := hBDAt0
  refine ⟨C8, hC8, fun j u huI hsmall => ?_⟩
  exact BdFam.bdB_of_inputs (hu j u huI) (heps j).1 (heps j).2 hC8
    (hAt0 j u huI) hsmall

end CriticalCollapse.BdFam.Source
