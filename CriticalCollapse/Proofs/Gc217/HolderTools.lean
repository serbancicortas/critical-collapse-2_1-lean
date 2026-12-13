module

public import CriticalCollapse.Proofs.CextO2.ConeData

@[expose] public section

/-!
# One-variable Holder bookkeeping for CTX-GC(a)

Source: L.684-688 (CTX-GC(a)): the Holder bounds for `Ψ″`
follow from the quotient formula `Ψ″ = [H_m″ − H_c″(Ψ)Ψ′²]/H_c′(Ψ)`. This file has the
real-variable steps: finite seminorms give pairwise bounds, Lipschitz bounds on short intervals
give Holder bounds, and the algebraic quotient difference.
-/

namespace CriticalCollapse.Gc217

open Set ZClass
open scoped ENNReal

/-- CTX-GC(a), calculus step: a finite one-variable Holder
seminorm `[f]_β` on `S` gives the pairwise bound `|f x − f y| ≤ [f]_β |x−y|^β` on `S`. -/
theorem pair_of_holderSemi1 {β : ℝ} {S : Set ℝ} {f : ℝ → ℝ}
    (hfin : holderSemi1 β S f ≠ ⊤) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    |f x - f y| ≤ (holderSemi1 β S f).toReal * |x-y|^β := by
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, abs_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg le_rfl _)
  · have hpos : 0 < |x-y|^β := Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) β
    have hle : ENNReal.ofReal (|f x - f y| / |x-y|^β) ≤ holderSemi1 β S f := by
      unfold holderSemi1
      exact le_iSup₂_of_le x hx (le_iSup₂_of_le y hy (le_iSup_of_le hxy le_rfl))
    have h2 := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle
    rwa [div_le_iff₀ hpos] at h2

/-- CTX-GC(a), calculus step: on a pair at distance at
most one, a Lipschitz increment is a `β`-Holder increment (`0 ≤ β ≤ 1`). -/
theorem abs_le_rpow_of_abs_le_one {β t : ℝ} (hβ1 : β ≤ 1) (ht : |t| ≤ 1) :
    |t| ≤ |t|^β := by
  rcases (abs_nonneg t).eq_or_lt with h0 | h0
  · rw [← h0]
    exact Real.rpow_nonneg le_rfl _
  · have h := Real.rpow_le_rpow_of_exponent_ge h0 ht hβ1
    rwa [Real.rpow_one] at h

/-- CTX-GC(a), calculus step: `s^β ≤ 1 + s` for `s ≥ 0` and
`0 ≤ β ≤ 1` (the Lipschitz factor of `Ψ` raised to `β`). -/
theorem rpow_le_one_add {β s : ℝ} (hs : 0 ≤ s) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    s^β ≤ 1 + s := by
  rcases le_or_gt s 1 with h | h
  · have := Real.rpow_le_one hs h hβ0
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h.le hβ1
    rw [Real.rpow_one] at this
    linarith

/-- CTX-GC(a), calculus step: a function on `[a,b]` whose
within-interval derivative is bounded by `B` is `B`-Lipschitz there. -/
theorem lipschitz_of_deriv_bound {a b B : ℝ} {g g' : ℝ → ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt g (g' t) (Icc a b) t)
    (hb : ∀ t ∈ Icc a b, |g' t| ≤ B) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |g x - g y| ≤ B * |x-y| := by
  have hm := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun t ht => by rw [Real.norm_eq_abs]; exact hb t ht) hy hx
  simpa only [Real.norm_eq_abs] using hm

/-- CTX-GC(a), algebraic step: if `E·S = A − B·P` at two points,
with `E(x) ≥ e > 0`, then the difference of the quotients `S` is controlled by the differences
of `A`, `B`, `P`, `E`:
`|S x − S y| ≤ e⁻¹(|A x−A y| + |B x||P x−P y| + |P y||B x−B y| + |S y||E x−E y|)`. -/
theorem quotient_pair {Sx Sy Ex Ey Ax Ay Bx By Px Py e : ℝ} (he : 0 < e) (hEx : e ≤ Ex)
    (hx : Ex*Sx = Ax - Bx*Px) (hy : Ey*Sy = Ay - By*Py) :
    |Sx - Sy| ≤ e⁻¹ * (|Ax-Ay| + |Bx| * |Px-Py| + |Py| * |Bx-By| + |Sy| * |Ex-Ey|) := by
  have hEx0 : 0 < Ex := he.trans_le hEx
  have key : Ex*(Sx-Sy) = (Ax-Ay) - Bx*(Px-Py) - Py*(Bx-By) - Sy*(Ex-Ey) := by
    linear_combination hx - hy
  have habs : Ex*|Sx-Sy| ≤ |Ax-Ay| + |Bx| * |Px-Py| + |Py| * |Bx-By| + |Sy| * |Ex-Ey| := by
    have h1 : |Ex*(Sx-Sy)| = Ex*|Sx-Sy| := by rw [abs_mul, abs_of_pos hEx0]
    rw [← h1, key]
    calc |(Ax-Ay) - Bx*(Px-Py) - Py*(Bx-By) - Sy*(Ex-Ey)|
        ≤ |Ax-Ay| + |Bx*(Px-Py)| + |Py*(Bx-By)| + |Sy*(Ex-Ey)| := by
          have := abs_sub (Ax-Ay - Bx*(Px-Py) - Py*(Bx-By)) (Sy*(Ex-Ey))
          have := abs_sub (Ax-Ay - Bx*(Px-Py)) (Py*(Bx-By))
          have := abs_sub (Ax-Ay) (Bx*(Px-Py))
          linarith
      _ = _ := by rw [abs_mul, abs_mul, abs_mul]
  have hS : 0 ≤ |Sx-Sy| := abs_nonneg _
  have h2 : e*|Sx-Sy| ≤ Ex*|Sx-Sy| := mul_le_mul_of_nonneg_right hEx hS
  rw [← div_eq_inv_mul, le_div_iff₀ he]
  linarith

end CriticalCollapse.Gc217
