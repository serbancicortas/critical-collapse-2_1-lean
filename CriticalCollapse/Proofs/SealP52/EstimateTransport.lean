module

public import CriticalCollapse.Proofs.SealP52.PositiveCoefficient

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.SealP52
open Set P5a288

/-- Graph node P:main-proposition-auxiliary-exterior-region (L2050–2051):
equality on the source rectangle preserves both source energies. -/
theorem energies_congr {a b T : ℝ} {f g : ℝ × ℝ → ℝ}
    (hfg : EqOn f g (Icc a b ×ˢ Icc 0 T)) (i : ℕ)
    {p : ℝ × ℝ} (hp : p ∈ Icc a b ×ˢ Icc 0 T) :
    exteriorFluxU (Icc a b ×ˢ Icc 0 T) f b i p =
      exteriorFluxU (Icc a b ×ˢ Icc 0 T) g b i p ∧
    exteriorEnergyV (Icc a b ×ˢ Icc 0 T) f b i p =
      exteriorEnergyV (Icc a b ×ˢ Icc 0 T) g b i p := by
  let Q := Icc a b ×ˢ Icc 0 T
  have hn (j : ℕ) : EqOn ((partialV Q)^[j] f) ((partialV Q)^[j] g) Q :=
    Calc.iterate_partialV_congr j hfg
  have hu (j : ℕ) : EqOn (partialU Q ((partialV Q)^[j] f))
      (partialU Q ((partialV Q)^[j] g)) Q := fun q hq => Calc.partialU_congr (hn j) hq
  have hU (u : ℝ) (hu : u ∈ uIcc p.1 b) : u ∈ Icc a b := by
    rw [uIcc_of_le hp.1.2] at hu
    exact ⟨hp.1.1.trans hu.1,hu.2⟩
  have hV (v : ℝ) (hv : v ∈ uIcc 0 p.2) : v ∈ Icc 0 T := by
    rw [uIcc_of_le hp.2.1] at hv
    exact ⟨hv.1,hv.2.trans hp.2.2⟩
  constructor
  · unfold exteriorFluxU
    apply intervalIntegral.integral_congr
    intro u hmem
    dsimp only
    rw [hu i (show (u,p.2) ∈ Q from ⟨hU u hmem,hp.2⟩)]
  · unfold exteriorEnergyV
    congr 1
    · apply intervalIntegral.integral_congr
      intro v hv
      dsimp only
      rw [hn (i+1) (show (p.1,v) ∈ Q from ⟨hp.1,hV v hv⟩)]
    · apply intervalIntegral.integral_congr
      intro u hu
      apply intervalIntegral.integral_congr
      intro v hv
      dsimp only
      rw [hn (i+1) (show (u,v) ∈ Q from ⟨hU u hu,hV v hv⟩)]

/-- Graph node P:main-proposition-auxiliary-exterior-region (L2008–2011):
equality on the source rectangle preserves the actual commuted residual,
including its top classical u-slice derivative. -/
theorem forcing_congr {a b T : ℝ} {f g r : ℝ × ℝ → ℝ}
    (hfg : EqOn f g (Icc a b ×ˢ Icc 0 T)) (i : ℕ) :
    EqOn (Cm232.renormalizedForcing (Icc a b) (Icc a b ×ˢ Icc 0 T) r f i)
      (Cm232.renormalizedForcing (Icc a b) (Icc a b ×ˢ Icc 0 T) r g i)
      (Icc a b ×ˢ Icc 0 T) := by
  let Q := Icc a b ×ˢ Icc 0 T
  have hn (j : ℕ) : EqOn ((partialV Q)^[j] f) ((partialV Q)^[j] g) Q :=
    Calc.iterate_partialV_congr j hfg
  have hm (j : ℕ) : EqOn (Cm232.mixedV (Icc a b) Q j f)
      (Cm232.mixedV (Icc a b) Q j g) Q := by
    intro p hp
    apply derivWithin_congr
    · intro u hu
      exact hn j ⟨hu,hp.2⟩
    · exact hn j hp
  intro p hp
  unfold Cm232.renormalizedForcing Cm232.waveCommutator
  rw [hm (i+1) hp,hn (i+1) hp,hm i hp]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [hn (i-(j+1)+1) hp,hm (i-(j+1)) hp]

/-- Graph node P:main-proposition-auxiliary-exterior-region (L2008–2011):
the landed commutator's shifted range sum is precisely the source Icc sum. -/
theorem forcing_formula (I : Set ℝ) (D : Set (ℝ × ℝ))
    (r f : ℝ × ℝ → ℝ) (i : ℕ) (p : ℝ × ℝ) :
    Cm232.renormalizedForcing I D r f i p =
      2 * Cm232.mixedV I D (i+1) f p +
        (partialU D r p / r p) * ((partialV D)^[i+1] f) p +
        (partialV D r p / r p) * Cm232.mixedV I D i f p +
        ∑ j ∈ Finset.Icc 1 i, (Nat.choose i j : ℝ) *
          (partialU D ((partialV D)^[j] (fun q => Real.log (r q))) p *
              ((partialV D)^[i-j+1] f) p +
            ((partialV D)^[j+1] (fun q => Real.log (r q))) p *
              Cm232.mixedV I D (i-j) f p) := by
  unfold Cm232.renormalizedForcing Cm232.waveCommutator
  congr 1
  rw [← Finset.Ico_succ_right_eq_Icc,Finset.sum_Ico_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Nat.add_comm 1 j,Nat.add_assoc]

end CriticalCollapse.SealP52
