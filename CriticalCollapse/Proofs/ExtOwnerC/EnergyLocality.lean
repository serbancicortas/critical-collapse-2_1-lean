module

public import CriticalCollapse.Proofs.P5a288.Energies
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set P5a288

/-- Source A3 (main-2026-12-04.tex L2050): the incoming flux depends
only on the scalar on its complete source rectangle, including the
frozen derivatives at the boundary. -/
theorem exteriorFluxU_congr_rectangle {a b T u V : ℝ} {f g : ℝ × ℝ → ℝ}
    (he : EqOn f g (Icc a b ×ˢ Icc 0 T))
    (hu : u ∈ Icc a b) (hV : V ∈ Icc 0 T) (i : ℕ) :
    exteriorFluxU (Icc a b ×ˢ Icc 0 T) f b i (u,V) =
      exteriorFluxU (Icc a b ×ˢ Icc 0 T) g b i (u,V) := by
  unfold exteriorFluxU
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s ∈ Icc u b := by simpa only [uIcc_of_le hu.2] using hs
  dsimp only
  rw [Calc.partialU_congr (fun p hp => Calc.iterate_partialV_congr i he hp)
    (show (s,V) ∈ Icc a b ×ˢ Icc 0 T from ⟨⟨hu.1.trans hs'.1,hs'.2⟩,hV⟩)]

/-- Source A4 (main-2026-12-04.tex L2051): both outgoing flux and
bulk energy depend only on the scalar on the source rectangle. -/
theorem exteriorEnergyV_congr_rectangle {a b T u V : ℝ} {f g : ℝ × ℝ → ℝ}
    (he : EqOn f g (Icc a b ×ˢ Icc 0 T))
    (hu : u ∈ Icc a b) (hV : V ∈ Icc 0 T) (i : ℕ) :
    exteriorEnergyV (Icc a b ×ˢ Icc 0 T) f b i (u,V) =
      exteriorEnergyV (Icc a b ×ˢ Icc 0 T) g b i (u,V) := by
  unfold exteriorEnergyV
  congr 1
  · apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc 0 V := by simpa only [uIcc_of_le hV.1] using ht
    dsimp only
    rw [Calc.iterate_partialV_congr (i+1) he
      (show (u,t) ∈ Icc a b ×ˢ Icc 0 T from ⟨hu,ht'.1,ht'.2.trans hV.2⟩)]
  · apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Icc u b := by simpa only [uIcc_of_le hu.2] using hs
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc 0 V := by simpa only [uIcc_of_le hV.1] using ht
    dsimp only
    rw [Calc.iterate_partialV_congr (i+1) he
      (show (s,t) ∈ Icc a b ×ˢ Icc 0 T from ⟨⟨hu.1.trans hs'.1,hs'.2⟩,ht'.1,ht'.2.trans hV.2⟩)]

end CriticalCollapse.ExtOwnerC
