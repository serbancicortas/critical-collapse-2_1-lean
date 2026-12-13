module

public import CriticalCollapse.Proofs.CondRIIE1_E.ChartGeometry
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter DoubleNull
open scoped Topology

set_option autoImplicit false

/-- At an incoming crossing the strict left side can be empty. Its trace
assertion still holds, and the signed jump is required only for a strict
left approach. -/
theorem riiE1E_traceFromClosures {S : Set (ℝ × ℝ)} {t : ℝ}
    {F : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} (hp : p ∈ S) (ht : p.2 = t)
    (hRight : closure (S ∩ Prod.snd ⁻¹' Ioi t) = S ∩ Prod.snd ⁻¹' Ici t)
    {strict : Prop}
    (hLeft : strict → closure (S ∩ Prod.snd ⁻¹' Iio t) = S ∩ Prod.snd ⁻¹' Iic t)
    (hEmpty : ¬ strict → S ∩ Prod.snd ⁻¹' Iio t = ∅)
    {f : Set (ℝ × ℝ) → ℝ × ℝ → ℝ} {l r : ℝ}
    (hl : Tendsto (f (F '' (S ∩ Prod.snd ⁻¹' Iio t)))
      (𝓝[F '' (S ∩ Prod.snd ⁻¹' Iio t)] (F p)) (𝓝 l))
    (hr : Tendsto (f (F '' (S ∩ Prod.snd ⁻¹' Ioi t)))
      (𝓝[F '' (S ∩ Prod.snd ⁻¹' Ioi t)] (F p)) (𝓝 r))
    (hfl : F p ∈ F '' closure (S ∩ Prod.snd ⁻¹' Iio t) →
      f (F '' closure (S ∩ Prod.snd ⁻¹' Iio t)) (F p) = l)
    (hfr : F p ∈ F '' closure (S ∩ Prod.snd ⁻¹' Ioi t) →
      f (F '' closure (S ∩ Prod.snd ⁻¹' Ioi t)) (F p) = r) :
    Tendsto (f (F '' (S ∩ Prod.snd ⁻¹' Iio t)))
      (𝓝[F '' (S ∩ Prod.snd ⁻¹' Iio t)] (F p))
      (𝓝 (f (F '' (S ∩ Prod.snd ⁻¹' Iic t)) (F p))) ∧
    Tendsto (f (F '' (S ∩ Prod.snd ⁻¹' Ioi t)))
      (𝓝[F '' (S ∩ Prod.snd ⁻¹' Ioi t)] (F p))
      (𝓝 (f (F '' (S ∩ Prod.snd ⁻¹' Ici t)) (F p))) ∧
    (strict → f (F '' (S ∩ Prod.snd ⁻¹' Ici t)) (F p) -
      f (F '' (S ∩ Prod.snd ⁻¹' Iic t)) (F p) = r - l) := by
  rw [hRight] at hfr
  have hrValue := hfr (mem_image_of_mem F ⟨hp, ht.ge⟩)
  refine ⟨?_, hrValue ▸ hr, fun hs => ?_⟩
  · by_cases hs : strict
    · have heq := hLeft hs
      rw [heq] at hfl
      rw [hfl (mem_image_of_mem F ⟨hp, ht.le⟩)]
      exact hl
    · simp [hEmpty hs]
  · rw [hLeft hs] at hfl
    rw [hrValue, hfl (mem_image_of_mem F ⟨hp, ht.le⟩)]

end CriticalCollapse.Cond
