module

public import CriticalCollapse.Proofs.NonColl.IncomingEqualRadius

@[expose] public section

namespace CriticalCollapse.NonColl

open Set

/-- Graph nodes BN-05e and P:main-noncollapsing-proposition#convergence-on-c-in
(TeX L.2823, L.2830 and EXTE-CLOSE §3.6). The exterior radius estimate follows
from the radius difference on the zero ray and the outgoing derivative
difference across the comparison rectangle. This is the radius calculation
in the printed C1 exterior comparison. -/
theorem exteriorRadiusDifference_fromZeroRay
    {a t Vsharp ε Czero Cder power : ℝ} {D D₀ : Set (ℝ × ℝ)}
    {r r₀ : ℝ × ℝ → ℝ} (hε : 0 ≤ ε) (hCder : 0 ≤ Cder)
    (hVsharp : 0 ≤ Vsharp)
    (hD : Icc a t ×ˢ Icc 0 Vsharp ⊆ D)
    (hD₀ : Icc a t ×ˢ Icc 0 Vsharp ⊆ D₀)
    (hr : DifferentiableOn ℝ r D) (hr₀ : DifferentiableOn ℝ r₀ D₀)
    (hZero : ∀ u ∈ Icc a t, |r (u, 0) - r₀ (u, 0)| ≤ Czero * ε * |u| ^ power)
    (hDerivative : ∀ u ∈ Icc a t, ∀ w ∈ Icc 0 Vsharp,
      |partialV D r (u, w) - partialV D₀ r₀ (u, w)| ≤ Cder * ε * |u| ^ power) :
    ∀ u ∈ Icc a t, ∀ w ∈ Icc 0 Vsharp,
      |r (u, w) - r₀ (u, w)| ≤ (Czero + Vsharp * Cder) * ε * |u| ^ power := by
  intro u hu w hw
  let f := fun v => r (u, v) - r₀ (u, v)
  have hSlice : MapsTo (fun v => (u, v)) (Icc 0 Vsharp) D := fun _ hv => hD ⟨hu, hv⟩
  have hSlice₀ : MapsTo (fun v => (u, v)) (Icc 0 Vsharp) D₀ := fun _ hv => hD₀ ⟨hu, hv⟩
  have hDeriv (v : ℝ) (hv : v ∈ Icc 0 Vsharp) :
      HasDerivWithinAt f (partialV D r (u, v) - partialV D₀ r₀ (u, v)) (Icc 0 Vsharp) v := by
    have h := Bnc181.hasDerivWithinAt_slice_v (hr (u, v) (hSlice hv)) hSlice
    have h₀ := Bnc181.hasDerivWithinAt_slice_v (hr₀ (u, v) (hSlice₀ hv)) hSlice₀
    exact h.sub h₀
  have hShift := (convex_Icc 0 Vsharp).norm_image_sub_le_of_norm_hasDerivWithin_le
    hDeriv (fun v hv => by simpa only [Real.norm_eq_abs] using hDerivative u hu v hv)
    (left_mem_Icc.mpr hVsharp) hw
  simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hw.1] at hShift
  change |f w| ≤ _
  calc
    |f w| ≤ |f w - f 0| + |f 0| := by
      simpa only [sub_add_cancel] using abs_add_le (f w - f 0) (f 0)
    _ ≤ (Cder * ε * |u| ^ power) * w + Czero * ε * |u| ^ power :=
      add_le_add hShift (hZero u hu)
    _ ≤ (Cder * ε * |u| ^ power) * Vsharp + Czero * ε * |u| ^ power :=
      add_le_add (mul_le_mul_of_nonneg_left hw.2 (by positivity)) le_rfl
    _ = (Czero + Vsharp * Cder) * ε * |u| ^ power := by ring

end CriticalCollapse.NonColl
