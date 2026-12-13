module

public import CriticalCollapse.Proofs.BnChainB.RectangleClosure
public import CriticalCollapse.Proofs.P51x289.Restriction
public import CriticalCollapse.Proofs.Ode4.BN08JetTransport

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set

/-- Graph nodes BNCD-TU/BNCD-ALG (BNCD-CLOSE §§3.6-3.7), localization
to an off-centre closed rectangle. The original solution may contain
the centre. Every output derivative is taken within its original domain;
restriction and all jet identifications, including edge values, are
proved internally. The constant precedes all domains and fields. -/
theorem bncdALG_ambient_rectangle (Λ m M C L : ℝ)
    (hm : 0 < m) (hM : 1 ≤ M) (hC : 0 ≤ C) :
    ∃ K > 0, ∀ (a b c d : ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
    a < b → c < d → b-a ≤ L →
    IsDoubleNullSolution 3 Λ D Ω r φ →
    Icc a b ×ˢ Icc c d ⊆ D →
    (∀ p ∈ Icc a b ×ˢ Icc c d, m ≤ r p) →
    (∀ p ∈ Icc a b ×ˢ Icc c d,
      |r p| ≤ M ∧ |Ω p| ≤ M ∧ |partialU D r p| ≤ M ∧
      |partialU D φ p| ≤ M ∧ |partialV D r p| ≤ M ∧ |partialV D φ p| ≤ M ∧
      |partialV D (fun q => Real.log (Ω q)) p| ≤ M) →
    (∀ p ∈ Icc a b ×ˢ Icc c d,
      |partialU D (fun q => Real.log (Ω q)) p| ≤ M) →
    (∀ ξ ∈ Icc c d, ∀ k : ℕ, 2 ≤ k → k ≤ 3 →
      |((partialV D)^[k] r) (b,ξ)|+|((partialV D)^[k] φ) (b,ξ)|+
      |((partialV D)^[k] (fun q => Real.log (Ω q))) (b,ξ)| ≤ C) →
    ∀ p ∈ Icc a b ×ˢ Icc c d,
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        (|((partialV D)^[j] r) p|+|((partialV D)^[j] φ) p|+
          |((partialV D)^[j] (fun q => Real.log (Ω q))) p| ≤ K) ∧
        |((partialV D)^[j] Ω) p| ≤ K) ∧
      (∀ j : ℕ, j ≤ 2 →
        |partialU D (((partialV D)^[j]) r) p| ≤ K ∧
        |partialU D (((partialV D)^[j]) φ) p| ≤ K ∧
        |partialU D (((partialV D)^[j]) (fun q => Real.log (Ω q))) p| ≤ K ∧
        |partialU D (((partialV D)^[j]) Ω) p| ≤ K) := by
  obtain ⟨K,hK,hbound⟩ := bncdALG_rectangle_closure Λ m M C L hm hM hC
  refine ⟨K,hK,?_⟩
  intro a b c d D Ω r φ hab hcd hL hs hsub hr hb huω hdata
  let Q := Icc a b ×ˢ Icc c d
  have hcal := Ode4.bn08_rectangle_calculus ordConnected_Icc ordConnected_Icc
    (show (Icc a b).Nontrivial from ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩)
    (show (Icc c d).Nontrivial from ⟨c,⟨le_rfl,hcd.le⟩,d,⟨hcd.le,le_rfl⟩,hcd.ne⟩)
  have hQ : UniqueDiffOn ℝ Q := hcal.1
  have hsQ := Model2.isDoubleNullSolution_mono hs hsub hQ
  have hr3 : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le (by norm_num)
  have hφ3 := hs.2.2.2.2.1
  have hΩ3 := hs.2.2.1
  have hω3 : ContDiffOn ℝ 3 (fun q => Real.log (Ω q)) D :=
    hΩ3.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hV {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D) (j : ℕ) (hj : j ≤ 3) :
      EqOn ((partialV Q)^[j] f) ((partialV D)^[j] f) Q :=
    P51x289.normal_subset hsub hQ hs.2.1 j (hf.of_le (by exact_mod_cast hj))
  have hU {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D) :
      EqOn (partialU Q f) (partialU D f) Q :=
    fun p hp => Model2.partialU_subset hsub hQ hp
      (hf.differentiableOn (by norm_num) p (hsub hp))
  have hV1 {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D) :
      EqOn (partialV Q f) (partialV D f) Q := by
    simpa only [Function.iterate_one] using hV hf 1 (by norm_num)
  have hboundQ := hbound a b c d Q Ω r φ hab.le hcd hL hsQ hcal.2
    Subset.rfl hr (fun p hp => by
      simpa only [hU hr3 hp,hU hφ3 hp,hV1 hr3 hp,hV1 hφ3 hp,hV1 hω3 hp]
        using hb p hp)
    (fun p hp => by simpa only [hU hω3 hp] using huω p hp)
    (fun ξ hξ k hk2 hk3 => by
      have hp : (b,ξ) ∈ Q := ⟨⟨hab.le,le_rfl⟩,hξ⟩
      simpa only [hV hr3 k hk3 hp,hV hφ3 k hk3 hp,hV hω3 k hk3 hp]
        using hdata ξ hξ k hk2 hk3)
  have hUV {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D) (j : ℕ) (hj : j ≤ 2) :
      EqOn (partialU Q ((partialV Q)^[j] f))
        (partialU D ((partialV D)^[j] f)) Q :=
    P51x289.mixed_subset hsub hQ hs.2.1 j (hf.of_le (by exact_mod_cast (show j+1 ≤ 3 by omega)))
  intro p hp
  refine ⟨?_,?_⟩
  · intro j hj1 hj3
    simpa only [hV hr3 j hj3 hp,hV hφ3 j hj3 hp,hV hω3 j hj3 hp,hV hΩ3 j hj3 hp]
      using (hboundQ p hp).1 j hj1 hj3
  · intro j hj
    simpa only [hUV hr3 j hj hp,hUV hφ3 j hj hp,hUV hω3 j hj hp,hUV hΩ3 j hj hp]
      using (hboundQ p hp).2 j hj

end CriticalCollapse.BnChainB
