module

public import CriticalCollapse.Proofs.O2Chain.BondiLocalization

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory DoubleNull

private theorem positiveRadiusPatch
    {Λ : ℝ} {D S : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω2 r φ) (hSD : S ⊆ D)
    (hS : ∀ p ∈ S, 0 < r p ∧ 0 < partialV D r p) :
    ∃ O : Set (ℝ × ℝ), IsOpen O ∧ S ⊆ D ∩ O ∧
      ∀ p ∈ D ∩ O, 0 < r p ∧ 0 < partialV D r p := by
  have hR := hSol.2.2.2.1.continuousOn
  have hV := (contDiffOn_partialV (n := 1)
    (hSol.2.2.2.1.of_le (by norm_num)) hSol.2.1).continuousOn
  obtain ⟨Orad, hOrad, hr⟩ := continuousOn_iff'.mp hR (Ioi 0) isOpen_Ioi
  obtain ⟨Oout, hOout, hv⟩ := continuousOn_iff'.mp hV (Ioi 0) isOpen_Ioi
  refine ⟨Orad ∩ Oout, hOrad.inter hOout, ?_, ?_⟩
  · intro p hp
    have hpD := hSD hp
    have pr : p ∈ r ⁻¹' Ioi 0 ∩ D := ⟨(hS p hp).1, hpD⟩
    have pv : p ∈ (partialV D r) ⁻¹' Ioi 0 ∩ D := ⟨(hS p hp).2, hpD⟩
    rw [hr] at pr
    rw [hv] at pv
    exact ⟨hpD, pr.1, pv.1⟩
  · intro p hp
    have pr : p ∈ Orad ∩ D := ⟨hp.2.1, hp.1⟩
    have pv : p ∈ Oout ∩ D := ⟨hp.2.2, hp.1⟩
    rw [← hr] at pr
    rw [← hv] at pv
    exact ⟨pr.1, pv.1⟩

/-- Graph node O2-D2 (RR-O2 §8.2): exact Duhamel on the fixed
characteristic, with radius and outgoing positivity needed only at
points of that segment. Relative continuity of the actual solution
supplies the open patches used to restrict the equations. -/
theorem o2D2_solutionDuhamel_of_segment
    {Λ a b v : ℝ} {D De : Set (ℝ × ℝ)}
    {Ω2 r φ Ω2e re φe : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω2 r φ)
    (hSole : IsDoubleNullSolution 3 Λ De Ω2e re φe)
    (hab : a ≤ b)
    (hseg : ∀ t ∈ Icc a b, (t, v) ∈ D ∩ closure (interior D) ∧
      0 < r (t, v) ∧ 0 < partialV D r (t, v))
    (hsege : ∀ t ∈ Icc a b, (t, v) ∈ De ∩ closure (interior De) ∧
      0 < re (t, v) ∧ 0 < partialV De re (t, v))
    (ε : ℝ) :
    let Θ := bondiRadial D r (bondiRadial D r φ)
    let Θe := bondiRadial De re (bondiRadial De re φe)
    let Ψ := fun q => Θe q - (1 - ε) * Θ q
    let source := fun q =>
      (bondiSecondSource Λ De Ω2e re φe q - (1 - ε) * bondiSecondSource Λ D Ω2 r φ q) -
        (1 - ε) * (bondiSecondCoefficient Λ De Ω2e re q -
          bondiSecondCoefficient Λ D Ω2 r q) * Θ q
    Ψ (a, v) =
      (Real.sqrt (re (b, v) / re (a, v)) *
        (partialV De re (b, v) / partialV De re (a, v)) ^ 2) * Ψ (b, v) -
      ∫ t in a..b, (Real.sqrt (re (t, v) / re (a, v)) *
        (partialV De re (t, v) / partialV De re (a, v)) ^ 2) * source (t, v) := by
  let S := (fun t : ℝ => (t, v)) '' Icc a b
  have hSub : S ⊆ D := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hseg t ht).1.1
  have hSube : S ⊆ De := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hsege t ht).1.1
  obtain ⟨O, hO, hDO, hpos⟩ := positiveRadiusPatch hSol hSub (by
    rintro _ ⟨t, ht, rfl⟩
    exact (hseg t ht).2)
  obtain ⟨Oe, hOe, hDeOe, hpose⟩ := positiveRadiusPatch hSole hSube (by
    rintro _ ⟨t, ht, rfl⟩
    exact (hsege t ht).2)
  exact o2D2_solutionDuhamel_local hSol hSole hO hOe (fun p hp => (hpos p hp).1)
    (fun p hp => (hpos p hp).2) (fun p hp => (hpose p hp).1) (fun p hp => (hpose p hp).2)
    hab (fun t ht => hDO ⟨t, ht, rfl⟩) (fun t ht => (hseg t ht).1.2)
    (fun t ht => hDeOe ⟨t, ht, rfl⟩) (fun t ht => (hsege t ht).1.2) ε

end CriticalCollapse.O2Chain
