module

public import CriticalCollapse.Proofs.Loc4D3.Commutation
public import CriticalCollapse.Proofs.Loc4D3.Bounds
public import CriticalCollapse.Proofs.D1K0.FirstOrder

/-!
# LOC4-D: commutation and sharp estimates at every order

The carrier is
`Abel.sideD` on the closed `Abel.sideTriangle`. All derivatives are within
that triangle. The exact-order seminorm is the
`Inv.fieldOrderNorm`. No boundedness assumptions are added: compactness and
source regularity supply boundedness through `bddAbove_fieldOrderSet`.
-/

@[expose] public section

namespace CriticalCollapse.Loc4D3

open Set Abel Loc4 Loc4b _root_.CriticalCollapse.Inv

/-- Graph node LOC4-D(a): t derivatives commute
with D through order m−1, expressed in the exact-order carrier. -/
theorem loc4D_tCommute {t₀ δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : 2 ≤ m)
    {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ (m - 1 : ℕ) H (sideTriangle t₀ δ))
    {b : ℕ} (hb : b ≤ m - 1) {p : ℝ × ℝ} (hp : p ∈ sideTriangle t₀ δ) :
    fieldPartial b (sideTriangle t₀ δ) (sideD H) p (fun _ => 1) =
      sideD (fun q => fieldPartial b (sideTriangle t₀ δ) H q (fun _ => 1)) p := by
  have hs := (d1Dom_sideTriangle t₀ hδ).udiff
  have hHb : ContDiffOn ℝ b H (sideTriangle t₀ δ) := hH.of_le (by exact_mod_cast hb)
  have hDb : ContDiffOn ℝ b (sideD H) (sideTriangle t₀ δ) :=
    (Loc4b.loc4D_regularityAndWave hδ hm hH).1.of_le (by exact_mod_cast (by omega : b ≤ m))
  have hc := loc4D_tCommute_iterate hδ b (m - 1 - b)
    (by simpa [Nat.sub_add_cancel hb] using hH)
  rw [fieldPartial_t hs b hDb hp, hc hp]
  exact (D1K0.sideD_congr_on (fun q hq => fieldPartial_t hs b hHb hq) hp).symm

/-- Graph node LOC4-D(b): the canonical
mixed derivative with a+b=m satisfies the source floor(a/2) bound. -/
theorem loc4D_mixedBound {t₀ δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : 2 ≤ m)
    {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ (m - 1 : ℕ) H (sideTriangle t₀ δ))
    (a b : ℕ) (hab : a + b = m) {p : ℝ × ℝ} (hp : p ∈ sideTriangle t₀ δ) :
    |(partialU (sideTriangle t₀ δ))^[a]
        ((partialV (sideTriangle t₀ δ))^[b] (sideD H)) p| ≤
      ((a / 2 : ℕ) : ℝ) * fieldOrderNorm (m - 2) (sideTriangle t₀ δ) H +
        p.1 * fieldOrderNorm (m - 1) (sideTriangle t₀ δ) H := by
  have hreg := (Loc4b.loc4D_regularityAndWave hδ hm hH).1
  subst m
  obtain ⟨d, hd, heq⟩ := mixed_word (d1Dom_sideTriangle t₀ hδ).udiff a b hreg
  rw [← heq hp]
  simpa only [hd] using loc4D_allWordBound hδ hm hH d hp

/-- Graph node LOC4-D, all clauses: C^m regularity,
wave equation, t commutation, sharp mixed-partial bound, and the exact-order
top seminorm bound, under only m≥2 and H∈C^(m−1) on the closed triangle. -/
theorem loc4D {t₀ δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : 2 ≤ m)
    {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ (m - 1 : ℕ) H (sideTriangle t₀ δ)) :
    ContDiffOn ℝ m (sideD H) (sideTriangle t₀ δ) ∧
    (∀ p ∈ sideTriangle t₀ δ,
      partialU (sideTriangle t₀ δ) (partialU (sideTriangle t₀ δ) (sideD H)) p -
        partialV (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) (sideD H)) p = H p) ∧
    (∀ b ≤ m - 1, ∀ p ∈ sideTriangle t₀ δ,
      fieldPartial b (sideTriangle t₀ δ) (sideD H) p (fun _ => 1) =
        sideD (fun q => fieldPartial b (sideTriangle t₀ δ) H q (fun _ => 1)) p) ∧
    (∀ a b, a + b = m → ∀ p ∈ sideTriangle t₀ δ,
      |(partialU (sideTriangle t₀ δ))^[a]
          ((partialV (sideTriangle t₀ δ))^[b] (sideD H)) p| ≤
        ((a / 2 : ℕ) : ℝ) * fieldOrderNorm (m - 2) (sideTriangle t₀ δ) H +
          p.1 * fieldOrderNorm (m - 1) (sideTriangle t₀ δ) H) ∧
    fieldOrderNorm m (sideTriangle t₀ δ) (sideD H) ≤
      ((m / 2 : ℕ) : ℝ) * fieldOrderNorm (m - 2) (sideTriangle t₀ δ) H +
        (δ / 2) * fieldOrderNorm (m - 1) (sideTriangle t₀ δ) H := by
  obtain ⟨hreg, hwave⟩ := Loc4b.loc4D_regularityAndWave hδ hm hH
  exact ⟨hreg, hwave, fun b hb p hp => loc4D_tCommute hδ hm hH hb hp,
    fun a b hab p hp => loc4D_mixedBound hδ hm hH a b hab hp,
    loc4D_topNorm hδ hm hH⟩

end CriticalCollapse.Loc4D3
