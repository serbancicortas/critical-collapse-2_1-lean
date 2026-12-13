module

public import CriticalCollapse.Proofs.BnChainB.IntegralJets
public import CriticalCollapse.Proofs.BnChainB.Algebra

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set

/-- Graph node BNCD-TU, actual-field integral transport through order three
(BNCD-CLOSE §3.6). All source terms are proved C2 from the frozen C3
solution and the positive radius. The commuted identities use C3 scalar
and log lapse; a fourth scalar/lapse derivative is never an input. -/
theorem bncdTU_field_integrals {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hrpos : ∀ p ∈ D, r p ≠ 0)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c < d)
    (hsub : Icc a b ×ˢ Icc c d ⊆ D) :
    ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ ξ ∈ Icc c d,
      ((partialV D)^[k] r) (a,ξ) = ((partialV D)^[k] r) (b,ξ)-
        (∫ s in a..b, ((partialV D)^[k-1] (fun p => (Λ/2)*Ω p*r p)) (s,ξ)) ∧
      ((partialV D)^[k] φ) (a,ξ) = ((partialV D)^[k] φ) (b,ξ)-
        (∫ s in a..b, ((partialV D)^[k-1] (scalarWaveSource D r φ)) (s,ξ)) ∧
      ((partialV D)^[k] (fun p => Real.log (Ω p))) (a,ξ) =
        ((partialV D)^[k] (fun p => Real.log (Ω p))) (b,ξ)-
          (∫ s in a..b, ((partialV D)^[k-1]
            (fun p => -partialU D φ p*partialV D φ p+(Λ/2)*Ω p)) (s,ξ)) := by
  have hD := hsol.2.1
  have hΩ2 : ContDiffOn ℝ 2 Ω D := hsol.2.2.1.of_le (by norm_num)
  have hr3 : ContDiffOn ℝ 3 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hr2 : ContDiffOn ℝ 2 r D := hr3.of_le (by norm_num)
  have hφ3 := hsol.2.2.2.2.1
  have hell3 : ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) D :=
    hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
  have hUr : ContDiffOn ℝ 2 (partialU D r) D := Calc.contDiffOn_partialU hD hr3
  have hVr : ContDiffOn ℝ 2 (partialV D r) D := Calc.contDiffOn_partialV hD hr3
  have hUφ : ContDiffOn ℝ 2 (partialU D φ) D := Calc.contDiffOn_partialU hD hφ3
  have hVφ : ContDiffOn ℝ 2 (partialV D φ) D := Calc.contDiffOn_partialV hD hφ3
  have hG : ContDiffOn ℝ 2 (scalarWaveSource D r φ) D := by
    unfold scalarWaveSource
    exact ((hUr.mul hVφ).add (hVr.mul hUφ)).neg.div (contDiffOn_const.mul hr2)
      (fun p hp => mul_ne_zero (by norm_num) (hrpos p hp))
  have hR : ContDiffOn ℝ 2 (fun p => (Λ/2)*Ω p*r p) D :=
    (contDiffOn_const.mul hΩ2).mul hr2
  have hEll : ContDiffOn ℝ 2 (fun p => -partialU D φ p*partialV D φ p+(Λ/2)*Ω p) D :=
    (hUφ.neg.mul hVφ).add (contDiffOn_const.mul hΩ2)
  have heR : EqOn (partialU D (partialV D r)) (fun p => (Λ/2)*Ω p*r p) D :=
    fun p hp => (bncdALG_first_identities hsol hp (hrpos p hp)).1
  have heG : EqOn (partialU D (partialV D φ)) (scalarWaveSource D r φ) D :=
    fun p hp => (bncdALG_first_identities hsol hp (hrpos p hp)).2.1
  have heEll : EqOn (partialU D (partialV D (fun p => Real.log (Ω p))))
      (fun p => -partialU D φ p*partialV D φ p+(Λ/2)*Ω p) D :=
    fun p hp => (bncdALG_first_identities hsol hp (hrpos p hp)).2.2
  intro k hk1 hk3 ξ hξ
  exact ⟨bncdTU_commuted_integrals hD hab hcd hsub hr3 hR heR k hk1 hk3 ξ hξ,
    bncdTU_commuted_integrals hD hab hcd hsub hφ3 hG heG k hk1 hk3 ξ hξ,
    bncdTU_commuted_integrals hD hab hcd hsub hell3 hEll heEll k hk1 hk3 ξ hξ⟩

end CriticalCollapse.BnChainB
