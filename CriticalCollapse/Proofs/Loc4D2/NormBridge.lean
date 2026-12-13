module

public import CriticalCollapse.Proofs.Inv1.LOC4D
public import CriticalCollapse.Proofs.Inv1.CTXInv1

/-!
# Norm bridge for LOC4-D

The source seminorm `|f|_k` is the supremum of absolute values of all exact-order
coordinate words on the sideways triangle. This file records the sup-norm step converting a pointwise word
estimate into the top-order estimate.
-/

@[expose] public section

namespace CriticalCollapse
namespace Loc4D2

open Set Abel _root_.CriticalCollapse.Inv

/-- If every exact-order coordinate derivative is bounded by `C`, then the
source order seminorm is bounded by `C`. -/
theorem fieldOrderNorm_le_of_pointwise (k : ℕ) (D : Set (ℝ × ℝ))
    (f : ℝ × ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hpoint : ∀ d : Fin k → Fin 2, ∀ p ∈ D, |fieldPartial k D f p d| ≤ C) :
    fieldOrderNorm k D f ≤ C := by
  unfold fieldOrderNorm fieldOrderSet
  apply Real.sSup_le
  · rintro z ⟨d, p, hp, rfl⟩
    exact hpoint d p hp
  · exact hC

/-- The zero-fold t derivative commutes with `D` by the order-zero convention
for `fieldPartial b = 0`). -/
theorem loc4D_tCommute_zero {t₀ δ : ℝ} {m : ℕ} (_hm : 2 ≤ m)
    {H : ℝ × ℝ → ℝ} :
    ∀ p ∈ sideTriangle t₀ δ,
      fieldPartial 0 (sideTriangle t₀ δ) (sideD H) p (Fin.elim0) =
        sideD (fun q => fieldPartial 0 (sideTriangle t₀ δ) H q Fin.elim0) p := by
  intro p hp
  simp [fieldPartial]

/-- The order-`m` pointwise estimate for every coordinate word implies the
top-order seminorm bound in LOC4-D(c), using `rho ≤ delta/2`
. -/
theorem loc4D_topNorm_of_allWordBounds {t₀ δ : ℝ} (hδ : 0 < δ)
    {m : ℕ} (hm : 2 ≤ m) {H : ℝ × ℝ → ℝ}
    (hpoint : ∀ d : Fin m → Fin 2, ∀ p ∈ sideTriangle t₀ δ,
      |fieldPartial m (sideTriangle t₀ δ) (sideD H) p d| ≤
        (m / 2) * fieldOrderNorm (m - 2) (sideTriangle t₀ δ) H +
          p.1 * fieldOrderNorm (m - 1) (sideTriangle t₀ δ) H) :
    fieldOrderNorm m (sideTriangle t₀ δ) (sideD H) ≤
      (m / 2) * fieldOrderNorm (m - 2) (sideTriangle t₀ δ) H +
        (δ / 2) * fieldOrderNorm (m - 1) (sideTriangle t₀ δ) H := by
  have hn0 : 0 ≤ fieldOrderNorm (m - 2) (sideTriangle t₀ δ) H :=
    fieldOrderNorm_nonneg _ _ _
  have hn1 : 0 ≤ fieldOrderNorm (m - 1) (sideTriangle t₀ δ) H :=
    fieldOrderNorm_nonneg _ _ _
  apply fieldOrderNorm_le_of_pointwise m (sideTriangle t₀ δ) (sideD H)
  · positivity
  · intro d p hp
    have hrho := hp.2.1
    calc
      |fieldPartial m (sideTriangle t₀ δ) (sideD H) p d| ≤
          (m / 2) * fieldOrderNorm (m - 2) (sideTriangle t₀ δ) H +
            p.1 * fieldOrderNorm (m - 1) (sideTriangle t₀ δ) H := hpoint d p hp
      _ ≤ (m / 2) * fieldOrderNorm (m - 2) (sideTriangle t₀ δ) H +
            (δ / 2) * fieldOrderNorm (m - 1) (sideTriangle t₀ δ) H := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hrho hn1)

end Loc4D2
end CriticalCollapse
