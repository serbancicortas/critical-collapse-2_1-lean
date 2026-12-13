module

public import CriticalCollapse.Proofs.Ext.Gronwall
public import CriticalCollapse.Proofs.BnChainB.Algebra
public import CriticalCollapse.Proofs.Energy2.EnergyIdentity

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set MeasureTheory

/-- Graph node BNCD-TU, backward integral comparison (BNCD-CLOSE §3.6).
Only continuity of the top jet and its integral inequality are used.
In particular, this analytic helper assumes no fourth scalar or lapse
derivative and does not replace the source PDE derivation of the inequality. -/
theorem bncdTU_integral_bound {a b A B C L : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hL : b-a ≤ L) (hf : ContinuousOn f (Icc a b))
    (hI : ∀ t ∈ Icc a b, f t ≤ C+∫ s in t..b, A*f s+B) :
    ∀ t ∈ Icc a b, f t ≤ (C+L*B)*Real.exp (A*L) := by
  have hL0 : 0 ≤ L := (sub_nonneg.mpr hab).trans hL
  have hred : ∀ t ∈ Icc a b, f t ≤ (C+L*B)+∫ s in t..b, A*f s := by
    intro t ht
    have hsub : uIcc t b ⊆ Icc a b := by
      rw [uIcc_of_le ht.2]
      exact Icc_subset_Icc ht.1 le_rfl
    have hint : IntervalIntegrable (fun s => A*f s) volume t b :=
      ((hf.mono hsub).const_mul A).intervalIntegrable
    have he := hI t ht
    rw [intervalIntegral.integral_add hint intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul] at he
    have hlen : b-t ≤ L := (by linarith [ht.1] : b-t ≤ b-a).trans hL
    nlinarith
  have hg := Ext.gronwall_integral_backward_of_antitoneOn hf
    (a := fun _ => C+L*B) (k := fun _ => A) continuousOn_const
    (fun _ _ _ _ _ => le_rfl) continuousOn_const (fun _ _ => hA) hred
  intro t ht
  have hh := hg t ht
  rw [intervalIntegral.integral_const,smul_eq_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by nlinarith [ht.1])) (by positivity))

/-- Graph node BNCD-TU, the order-two/order-three induction after the
source remainders have been bounded (BNCD-CLOSE §3.6). Constants precede
all jets. The third-order hypothesis is integral, avoiding an unsupported
classical u derivative of the third xi derivative. -/
theorem bncdTU_two_three {a b A B₂ B₃ C L : ℝ} {f₂ f₃ : ℝ → ℝ}
    (hab : a ≤ b) (hA : 0 ≤ A) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃) (hC : 0 ≤ C)
    (hL : b-a ≤ L) (hf₂ : ContinuousOn f₂ (Icc a b)) (hf₃ : ContinuousOn f₃ (Icc a b))
    (hI₂ : ∀ t ∈ Icc a b, f₂ t ≤ C+∫ s in t..b, A*f₂ s+B₂)
    (hI₃ : ∀ t ∈ Icc a b, f₃ t ≤ C+∫ s in t..b, A*f₃ s+B₃) :
    ∃ M > 0, ∀ t ∈ Icc a b, f₂ t ≤ M ∧ f₃ t ≤ M := by
  have h₂ := bncdTU_integral_bound hab hA hB₂ hC hL hf₂ hI₂
  have h₃ := bncdTU_integral_bound hab hA hB₃ hC hL hf₃ hI₃
  refine ⟨max 1 (max ((C+L*B₂)*Real.exp (A*L)) ((C+L*B₃)*Real.exp (A*L))),
    zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro t ht
  exact ⟨(h₂ t ht).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (h₃ t ht).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- Graph node BNCD-TU, the first actual characteristic integral identities
(BNCD-CLOSE §3.6). All three fields use the same u-segment in the same
solution. These identities are the ones subsequently differentiated in xi. -/
theorem bncdTU_first_integrals {Λ u b ξ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hub : u ≤ b) (hseg : ∀ s ∈ Icc u b, (s,ξ) ∈ D)
    (hrpos : ∀ s ∈ Icc u b, r (s,ξ) ≠ 0) :
    partialV D r (u,ξ) = partialV D r (b,ξ)-
      ∫ s in u..b, (Λ/2)*Ω (s,ξ)*r (s,ξ) ∧
    partialV D φ (u,ξ) = partialV D φ (b,ξ)-
      ∫ s in u..b, scalarWaveSource D r φ (s,ξ) ∧
    partialV D (fun q => Real.log (Ω q)) (u,ξ) =
      partialV D (fun q => Real.log (Ω q)) (b,ξ)+
        ∫ s in u..b, partialU D φ (s,ξ)*partialV D φ (s,ξ)-(Λ/2)*Ω (s,ξ) := by
  have hD := hsol.2.1
  have hr2 : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hφ2 : ContDiffOn ℝ 2 φ D := hsol.2.2.2.2.1.of_le (by norm_num)
  have hell2 : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) D :=
    (hsol.2.2.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).log
      (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
  have hseg' : ∀ s ∈ uIcc u b, (s,ξ) ∈ D := by
    simpa only [uIcc_of_le hub] using hseg
  have hiR := Energy2.integral_partialU_segment hD
    (DoubleNull.contDiffOn_partialV (n := 1) hr2 hD) hseg'
  have hiP := Energy2.integral_partialU_segment hD
    (DoubleNull.contDiffOn_partialV (n := 1) hφ2 hD) hseg'
  have hiL := Energy2.integral_partialU_segment hD
    (DoubleNull.contDiffOn_partialV (n := 1) hell2 hD) hseg'
  have heR : (∫ s in u..b, partialU D (partialV D r) (s,ξ)) =
      ∫ s in u..b, (Λ/2)*Ω (s,ξ)*r (s,ξ) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hub] at hs
    exact (bncdALG_first_identities hsol (hseg s hs) (hrpos s hs)).1
  have heP : (∫ s in u..b, partialU D (partialV D φ) (s,ξ)) =
      ∫ s in u..b, scalarWaveSource D r φ (s,ξ) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hub] at hs
    exact (bncdALG_first_identities hsol (hseg s hs) (hrpos s hs)).2.1
  have heL : (∫ s in u..b, partialU D (partialV D (fun q => Real.log (Ω q))) (s,ξ)) =
      -(∫ s in u..b, partialU D φ (s,ξ)*partialV D φ (s,ξ)-(Λ/2)*Ω (s,ξ)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hub] at hs
    have he := (bncdALG_first_identities hsol (hseg s hs) (hrpos s hs)).2.2
    linarith
  rw [heR] at hiR
  rw [heP] at hiP
  rw [heL] at hiL
  exact ⟨by linarith,by linarith,by linarith⟩

end CriticalCollapse.BnChainB
