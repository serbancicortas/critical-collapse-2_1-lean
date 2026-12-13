module

public import CriticalCollapse.Proofs.Loc4b.D1Main

/-!
# LOC4-D: higher regularity and the D1 wave identity

The operator carrier is the `Abel.sideD`, defined by the source's
double integral in `Abel/DAlembert.lean`.
This file proves the regularity and wave identity used in the order-m argument.
The commutation and estimate are separate steps of that argument.
-/

@[expose] public section

namespace CriticalCollapse
namespace Loc4b

open Set Abel

/-- LOC4-D, regularity and wave-equation input:
if `m ≥ 2` and `H ∈ C^(m-1)` on the source triangle, then `D[H] ∈ C^m` and
satisfies the `rho`-versus-`t` wave identity. This is the regularity
portion of LOC4-D, supplied by GT-CT-D1. -/
theorem loc4D_regularityAndWave {t₀ δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : 2 ≤ m)
    {H : ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ (m - 1 : ℕ) H (sideTriangle t₀ δ)) :
    ContDiffOn ℝ m (sideD H) (sideTriangle t₀ δ) ∧
      ∀ p ∈ sideTriangle t₀ δ,
        partialU (sideTriangle t₀ δ) (partialU (sideTriangle t₀ δ) (sideD H)) p -
          partialV (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) (sideD H)) p = H p := by
  let n := m - 2
  have hn : n + 1 + 1 = m := by dsimp [n]; omega
  have hn' : n + 1 = m - 1 := by dsimp [n]; omega
  have hH' : ContDiffOn ℝ (n + 1 : ℕ) H (sideTriangle t₀ δ) := by
    rw [hn']
    exact hH
  obtain ⟨hreg, hwave, _hdata, _huniq, _hGamma⟩ := gtCtD1_kge1 t₀ hδ n hH'
  refine ⟨?_, hwave⟩
  simpa [hn] using hreg

end Loc4b
end CriticalCollapse
