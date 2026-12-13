module

public import CriticalCollapse.Proofs.BpChainB.Refined

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set

/-- BP-PERT-a#absorption,: the actual
source excess supremum is nonnegative and at most one half, and gives (3.5).
Finiteness follows from the edge bounds; no boundedness premise on T is used. -/
theorem bpPertA_excess_control {p : ℕ} {L u0 lam : ℝ}
    {E D R : Set (ℝ × ℝ)} {O0 r0 rl : ℝ × ℝ → ℝ}
    (hL : 0 ≤ L) (hR : R.Nonempty) (hv : ∀ q ∈ R, 0 ≤ q.2)
    (hx : ∀ q ∈ R, 0 ≤ coneX u0 E O0 r0 q.1)
    (hd : ∀ q ∈ R,
      0 ≤ partialV D rl q ∧ partialV D rl q ≤ (1/2)*Real.exp (-coneB L u0 E O0 r0 (q.1,0)) ∧
      0 ≤ partialV E r0 q ∧ partialV E r0 q ≤ (1/2)*Real.exp (-coneB L u0 E O0 r0 (q.1,0))) :
    (0 ≤ excessSup p L u0 lam E D R O0 r0 rl ∧
      excessSup p L u0 lam E D R O0 r0 rl ≤ 1/2) ∧
    ∀ q ∈ R, |partialV D rl q-partialV E r0 q| ≤
      M1 L*|lam| *q.2^(p+1)*Real.exp (-coneB L u0 E O0 r0 (q.1,0))*coneX u0 E O0 r0 q.1 +
      200*lam^2*q.2^(2*p+1) +
      Real.exp (-coneB L u0 E O0 r0 (q.1,0))*excessSup p L u0 lam E D R O0 r0 rl := by
  let b := fun u => coneB L u0 E O0 r0 (u,0)
  let P := fun q : ℝ × ℝ => M1 L*|lam| *q.2^(p+1)*Real.exp (-b q.1)*coneX u0 E O0 r0 q.1 +
    200*lam^2*q.2^(2*p+1)
  let F := fun q : ℝ × ℝ => Real.exp (b q.1)*max (|partialV D rl q-partialV E r0 q|-P q) 0
  have hP : ∀ q ∈ R, 0 ≤ P q := by
    intro q hq
    have hvq := hv q hq
    have hxq := hx q hq
    dsimp [P,M1]
    positivity
  have hF0 : ∀ q ∈ R, 0 ≤ F q := by
    intro q hq
    exact mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
  have hF1 : ∀ q ∈ R, F q ≤ 1/2 := by
    intro q hq
    obtain ⟨hl0,hl1,h00,h01⟩ := hd q hq
    have hab : |partialV D rl q-partialV E r0 q| ≤ (1/2)*Real.exp (-b q.1) :=
      abs_sub_le_iff.mpr ⟨by linarith only [hl1,h00],by linarith only [h01,hl0]⟩
    have hm : max (|partialV D rl q-partialV E r0 q|-P q) 0 ≤ (1/2)*Real.exp (-b q.1) :=
      max_le (by linarith only [hab,hP q hq]) (by positivity)
    have hh := mul_le_mul_of_nonneg_left hm (Real.exp_pos (b q.1)).le
    have he : Real.exp (b q.1)*Real.exp (-b q.1) = 1 := by
      rw [← Real.exp_add]; simp
    dsimp only [F]
    calc
      _ ≤ Real.exp (b q.1)*((1/2)*Real.exp (-b q.1)) := hh
      _ = 1/2 := by nlinarith only [he]
  have hbd : BddAbove (F '' R) := ⟨1/2,by rintro x ⟨q,hq,rfl⟩; exact hF1 q hq⟩
  have hne : (F '' R).Nonempty := hR.image F
  have hT1 : sSup (F '' R) ≤ 1/2 := csSup_le hne (by rintro x ⟨q,hq,rfl⟩; exact hF1 q hq)
  have hT0 : 0 ≤ sSup (F '' R) := by
    obtain ⟨q,hq⟩ := hR
    exact (hF0 q hq).trans (le_csSup hbd (mem_image_of_mem _ hq))
  have heT : excessSup p L u0 lam E D R O0 r0 rl = sSup (F '' R) := by
    simp only [excessSup,F,P,b,sub_sub]
  rw [heT]
  refine ⟨⟨hT0,hT1⟩,?_⟩
  intro q hq
  have hh := mul_le_mul_of_nonneg_left (le_csSup hbd (mem_image_of_mem F hq))
    (Real.exp_pos (-b q.1)).le
  have he : Real.exp (-b q.1)*Real.exp (b q.1) = 1 := by
    rw [← Real.exp_add]; simp
  dsimp only [F] at hh
  rw [← mul_assoc,he,one_mul] at hh
  have hm := le_max_left (|partialV D rl q-partialV E r0 q|-P q) 0
  change |partialV D rl q-partialV E r0 q| ≤ P q+Real.exp (-b q.1)*sSup (F '' R)
  linarith only [hh,hm]

end CriticalCollapse.BpChainB
