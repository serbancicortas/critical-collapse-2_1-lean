module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.Remainder
open Set

/-- EXT-BOOT, EXTE-CLOSE §3.5: each continuous weighted error
has a finite attained maximum on the actual closed common rectangle.
The weight is strictly positive even at the closed edges because b<0.
This supplies the finite suprema used by exterior_supremum_closure. -/
theorem exterior_weighted_maxima {a b W ε : ℝ}
    (hab : a < b) (hb : b < 0) (hW : 0 < W) (hε : 0 < ε)
    (F : Fin 4 → ℝ × ℝ → ℝ) (e : Fin 4 → ℝ)
    (hF : ∀ i, ContinuousOn (F i) (Icc a b ×ˢ Icc 0 W)) :
    ∃ M : Fin 4 → ℝ, ∀ i,
      0 ≤ M i ∧
      (∀ p ∈ Icc a b ×ˢ Icc 0 W, |F i p| ≤ M i*ε*|p.1|^(e i)) ∧
      ∃ p ∈ Icc a b ×ˢ Icc 0 W, M i = |F i p|/(ε*|p.1|^(e i)) := by
  classical
  let Q := Icc a b ×ˢ Icc (0:ℝ) W
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hQne : Q.Nonempty := ⟨(b,0),⟨⟨hab.le,le_rfl⟩,le_rfl,hW.le⟩⟩
  have hx (p : ℝ × ℝ) (hp : p ∈ Q) : 0 < |p.1| :=
    abs_pos.mpr (hp.1.2.trans_lt hb).ne
  have H : ∀ i, ∃ p ∈ Q, IsMaxOn (fun p => |F i p|/(ε*|p.1|^(e i))) Q p := by
    intro i
    apply hQ.exists_isMaxOn hQne
    exact (hF i).abs.div
      (continuousOn_const.mul (continuous_fst.abs.continuousOn.rpow_const
        (fun p hp => Or.inl (hx p hp).ne')))
      (fun p hp => (mul_pos hε (Real.rpow_pos_of_pos (hx p hp) _)).ne')
  choose p hp hmax using H
  let M : Fin 4 → ℝ := fun i => |F i (p i)|/(ε*|(p i).1|^(e i))
  refine ⟨M,?_⟩
  intro i
  refine ⟨by dsimp [M]; positivity,?_,p i,hp i,rfl⟩
  intro z hz
  have hh := hmax i hz
  have hd : 0 < ε*|z.1|^(e i) := mul_pos hε (Real.rpow_pos_of_pos (hx z hz) _)
  exact ((div_le_iff₀ hd).mp hh).trans_eq (by ring)

end CriticalCollapse.Remainder
