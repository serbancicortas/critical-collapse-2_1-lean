module

public import CriticalCollapse.Proofs.Gt10Ck.Persistence

@[expose] public section

namespace CriticalCollapse.Gt10Ck

open Set Goursat GGGou2

/-- Graph node GT-10#ck-persistence (GENERAL-THEORY L.352-364;
GTCONT-GAPS L.69, L.84-89): taking a frozen derivative word consumes
exactly its length from classical within-domain regularity. -/
theorem contDiffOn_wordPartial {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S)
    (w : List Bool) (n : ℕ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (n + w.length : ℕ) f S) :
    ContDiffOn ℝ n (wordPartial S w f) S := by
  induction w generalizing n with
  | nil => simpa only [wordPartial, List.length_nil, Nat.add_zero] using hf
  | cons b w ih =>
    have ht : ContDiffOn ℝ (n + 1 : ℕ) (wordPartial S w f) S :=
      ih (n + 1) (by simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hf)
    cases b with
    | false => exact Calc.contDiffOn_partialV hS ht
    | true => exact Calc.contDiffOn_partialU hS ht

/-- Graph node GT-10#ck-persistence (GENERAL-THEORY L.352-358;
GTCONT-GAPS L.69, L.84-89): each next letter of an admissible derivative
word is an actual one-sided derivative along its characteristic interval,
including boundary points, with value given by the frozen operator. -/
theorem wordPartial_hasDerivWithinAt {I J : Set ℝ}
    (hQ : UniqueDiffOn ℝ (I ×ˢ J)) (w : List Bool) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (1 + w.length : ℕ) f (I ×ˢ J))
    {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    HasDerivWithinAt (fun u => wordPartial (I ×ˢ J) w f (u, p.2))
      (wordPartial (I ×ˢ J) (true :: w) f p) I p.1 ∧
    HasDerivWithinAt (fun v => wordPartial (I ×ˢ J) w f (p.1, v))
      (wordPartial (I ×ˢ J) (false :: w) f p) J p.2 := by
  have hd := (contDiffOn_wordPartial hQ w 1 hf).differentiableOn one_ne_zero p hp
  exact ⟨Calc.hasDerivWithinAt_slice_partialU hp.2 hd,
    Calc.hasDerivWithinAt_slice_partialV hp.1 hd⟩

/-- Graph node GT-10#ck-persistence (GENERAL-THEORY L.352-365;
GTCONT-GAPS L.84-89): all pure and mixed derivative words of every
component are continuous through order `k`, and those of the radius
through order `k+1`, on exactly the original closed rectangle. -/
theorem gt10_ckPersistence_continuousDerivatives {Λ u₀ u₁ v₀ v₁ : ℝ}
    {k : ℕ} {X : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    (h : HasCkPersistence Λ u₀ u₁ v₀ v₁ k X) :
    let Q := uIcc u₀ u₁ ×ˢ uIcc v₀ v₁
    (∀ L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ, ∀ w : List Bool, w.length ≤ k →
      ContinuousOn (wordPartial Q w (fun p => L (X p))) Q) ∧
    (∀ w : List Bool, w.length ≤ k + 1 →
      ContinuousOn (wordPartial Q w (fun p => (X p).1)) Q) := by
  let Q := uIcc u₀ u₁ ×ˢ uIcc v₀ v₁
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_convex
    ((convex_uIcc _ _).prod (convex_uIcc _ _))
    (rectangle_interior_nonempty hu hv)
  constructor
  · intro L w hw
    have hf : ContDiffOn ℝ (0 + w.length : ℕ) (fun p => L (X p)) Q :=
      (L.contDiff.comp_contDiffOn h.1).of_le (by norm_cast; omega)
    exact (contDiffOn_wordPartial hQ w 0 hf).continuousOn
  · intro w hw
    have hf : ContDiffOn ℝ (0 + w.length : ℕ) (fun p => (X p).1) Q :=
      h.2.1.of_le (by norm_cast; omega)
    exact (contDiffOn_wordPartial hQ w 0 hf).continuousOn

/-- Graph node GT-10#ck-persistence (GENERAL-THEORY L.352-365;
GTCONT-GAPS L.69, L.84-89): all successive partial derivatives up to the
stated orders actually exist within their characteristic intervals, with the
frozen word values, also at every boundary point of the original rectangle. -/
theorem gt10_ckPersistence_derivativesExist {Λ u₀ u₁ v₀ v₁ : ℝ}
    {k : ℕ} {X : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    (h : HasCkPersistence Λ u₀ u₁ v₀ v₁ k X) :
    let I := uIcc u₀ u₁
    let J := uIcc v₀ v₁
    let Q := I ×ˢ J
    (∀ L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ, ∀ w : List Bool, w.length < k → ∀ p ∈ Q,
      HasDerivWithinAt (fun u => wordPartial Q w (fun q => L (X q)) (u, p.2))
        (wordPartial Q (true :: w) (fun q => L (X q)) p) I p.1 ∧
      HasDerivWithinAt (fun v => wordPartial Q w (fun q => L (X q)) (p.1, v))
        (wordPartial Q (false :: w) (fun q => L (X q)) p) J p.2) ∧
    (∀ w : List Bool, w.length ≤ k → ∀ p ∈ Q,
      HasDerivWithinAt (fun u => wordPartial Q w (fun q => (X q).1) (u, p.2))
        (wordPartial Q (true :: w) (fun q => (X q).1) p) I p.1 ∧
      HasDerivWithinAt (fun v => wordPartial Q w (fun q => (X q).1) (p.1, v))
        (wordPartial Q (false :: w) (fun q => (X q).1) p) J p.2) := by
  let Q := uIcc u₀ u₁ ×ˢ uIcc v₀ v₁
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_convex
    ((convex_uIcc _ _).prod (convex_uIcc _ _))
    (rectangle_interior_nonempty hu hv)
  constructor
  · intro L w hw p hp
    exact wordPartial_hasDerivWithinAt hQ w
      ((L.contDiff.comp_contDiffOn h.1).of_le (by norm_cast; omega)) hp
  · intro w hw p hp
    exact wordPartial_hasDerivWithinAt hQ w
      (h.2.1.of_le (by norm_cast; omega)) hp

end CriticalCollapse.Gt10Ck
