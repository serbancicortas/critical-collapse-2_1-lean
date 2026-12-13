module

public import CriticalCollapse.Proofs.B03265.CornerInitialProfile

@[expose] public section
namespace CriticalCollapse.B03265
open Set

/-- Graph node BNC09-03, domain cases: a nonempty
source rectangle supporting the frozen solution's unique-differentiability
contract has strictly positive sides. Thus no degenerate rectangle is
silently removed from the source quantifiers. -/
theorem bnc0903_rectangle_nondegenerate {c x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : UniqueDiffOn ℝ (cornerNullRectangle c x y)) : 0 < x ∧ 0 < y := by
  have hp : (c,c) ∈ cornerNullRectangle c x y :=
    ⟨⟨by linarith,le_rfl⟩,⟨le_rfl,by linarith⟩⟩
  constructor
  · by_contra hn
    have hx0 : x=0 := le_antisymm (not_lt.mp hn) hx
    have hd : HasFDerivWithinAt (fun p : ℝ × ℝ => p.1) (0 : (ℝ × ℝ) →L[ℝ] ℝ)
        (cornerNullRectangle c x y) (c,c) := by
      apply (hasFDerivWithinAt_const (𝕜 := ℝ) c (c,c) (cornerNullRectangle c x y)).congr
      · intro p hp'
        change p.1=c
        have h := hp'.1
        rw [hx0,sub_zero] at h
        exact le_antisymm h.2 h.1
      · rfl
    have he := (hu (c,c) hp).eq (hasFDerivAt_fst (p := (c,c))).hasFDerivWithinAt hd
    have hv := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1,0)) he
    norm_num at hv
  · by_contra hn
    have hy0 : y=0 := le_antisymm (not_lt.mp hn) hy
    have hd : HasFDerivWithinAt (fun p : ℝ × ℝ => p.2) (0 : (ℝ × ℝ) →L[ℝ] ℝ)
        (cornerNullRectangle c x y) (c,c) := by
      apply (hasFDerivWithinAt_const (𝕜 := ℝ) c (c,c) (cornerNullRectangle c x y)).congr
      · intro p hp'
        change p.2=c
        have h := hp'.2
        rw [hy0,add_zero] at h
        exact le_antisymm h.2 h.1
      · rfl
    have he := (hu (c,c) hp).eq (hasFDerivAt_snd (p := (c,c))).hasFDerivWithinAt hd
    have hv := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) he
    norm_num at hv

end CriticalCollapse.B03265
