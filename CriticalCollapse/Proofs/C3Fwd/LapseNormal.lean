module

public import CriticalCollapse.Proofs.C3Fwd.ExponentialDifference
public import CriticalCollapse.Proofs.Cm232.Difference
public import CriticalCollapse.Proofs.Bt233.Edges

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set

/-- Graph node P53G-DPRE, D2 on the frozen source domain
(P52-GAPS L198): the log-bootstrap implies the actual lapse-jet
difference with the exact V gain. Slice jets and exponential identities
are proved internally, including the incoming endpoint V=0. The
coefficient precedes the domain, fields, epsilon and all weight exponents. -/
theorem p53gDpre_lapse_normal_difference (n : ℕ) (C₀ L : ℝ)
    (hC₀ : 0 < C₀) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : Set (ℝ × ℝ)), UniqueDiffOn ℝ D →
      ∀ Ωδ Ωε : ℝ × ℝ → ℝ,
      ContDiffOn ℝ n Ωδ D → ContDiffOn ℝ n Ωε D →
      (∀ p ∈ D, 0 < Ωδ p) → (∀ p ∈ D, 0 < Ωε p) →
      ∀ u T x ε χ c w η : ℝ, 0 < T → 0 < x → 0 < ε →
      (∀ V ∈ Icc 0 T, (u,V) ∈ D) →
      (∀ V ∈ Icc 0 T, Ωδ (u,V) ≤ C₀*x^c) →
      (∀ V ∈ Icc 0 T, Ωε (u,V) ≤ C₀*x^c) →
      (∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ n →
        |((partialV D)^[j] (fun p => Real.log (Ωδ p))) (u,V)| ≤ L*x^((j:ℝ)*w)) →
      (∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ n →
        |((partialV D)^[j] (fun p => Real.log (Ωε p))) (u,V)| ≤ L*x^((j:ℝ)*w)) →
      (∀ V ∈ Icc 0 T, ∀ j ≤ n,
        |((partialV D)^[j] (fun p => Real.log (Ωδ p)-Real.log (Ωε p))) (u,V)| ≤
          ε^χ*V*x^((j:ℝ)*w+η)) →
      ∀ V ∈ Icc 0 T, ∀ j ≤ n,
        |((partialV D)^[j] (fun p => Ωδ p-Ωε p)) (u,V)| ≤
          C*ε^χ*V*x^((j:ℝ)*w+c+η) := by
  obtain ⟨C,hC,hbound⟩ := p53gDpre_lapse_difference_weights n C₀ L hC₀ hL
  refine ⟨C,hC,?_⟩
  intro D hD Ωδ Ωε hδ hεsol hpδ hpε u T x ε χ c w η hT hx hε
    htrace hΩδ hΩε hlogδ hlogε hA2 V hV j hj
  have hld : ContDiffOn ℝ n (fun p => Real.log (Ωδ p)) D :=
    hδ.log (fun p hp => (hpδ p hp).ne')
  have hle : ContDiffOn ℝ n (fun p => Real.log (Ωε p)) D :=
    hεsol.log (fun p hp => (hpε p hp).ne')
  by_cases hVp : 0 < V
  · have hsub : Icc 0 V ⊆ Icc 0 T := Icc_subset_Icc le_rfl hV.2
    have htr : ∀ t ∈ Icc 0 V, (u,t) ∈ D := fun t ht => htrace t (hsub ht)
    have hJ := uniqueDiffOn_Icc hVp
    have trace (i : ℕ) (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ n f D) (hi : i ≤ n) :=
      Bt233.iterate_partialV_trace hJ hD htr i
        (hf.of_le (by exact_mod_cast hi))
    have hfd : ContDiffOn ℝ n (fun t => Real.log (Ωδ (u,t))) (Icc 0 V) :=
      hld.comp (contDiffOn_const.prodMk contDiffOn_id) htr
    have hfe : ContDiffOn ℝ n (fun t => Real.log (Ωε (u,t))) (Icc 0 V) :=
      hle.comp (contDiffOn_const.prodMk contDiffOn_id) htr
    have hh := hbound (Icc 0 V) hJ (fun t => Real.log (Ωδ (u,t)))
      (fun t => Real.log (Ωε (u,t))) hfd hfe x ε V χ c w η hx hε hVp.le
      (fun t ht => by rw [Real.exp_log (hpδ (u,t) (htr t ht))]; exact hΩδ t (hsub ht))
      (fun t ht => by rw [Real.exp_log (hpε (u,t) (htr t ht))]; exact hΩε t (hsub ht))
      (fun i hi hin t ht => by rw [← trace i _ hld hin t ht]; exact hlogδ t (hsub ht) i hi hin)
      (fun i hi hin t ht => by rw [← trace i _ hle hin t ht]; exact hlogε t (hsub ht) i hi hin)
      (by
        intro i hin t ht
        change |iteratedDerivWithin i (fun t => Real.log (Ωδ (u,t))-Real.log (Ωε (u,t))) (Icc 0 V) t| ≤ _
        rw [← trace i _ (hld.sub hle) hin t ht]
        exact (hA2 t (hsub ht) i hin).trans (by gcongr; exact ht.2))
      j hj V ⟨hVp.le,le_rfl⟩
    have he : EqOn (fun t => Real.exp (Real.log (Ωδ (u,t)))-
        Real.exp (Real.log (Ωε (u,t)))) (fun t => Ωδ (u,t)-Ωε (u,t)) (Icc 0 V) := by
      intro t ht
      dsimp only
      rw [Real.exp_log (hpδ (u,t) (htr t ht)),Real.exp_log (hpε (u,t) (htr t ht))]
    rw [iteratedDerivWithin_congr he ⟨hVp.le,le_rfl⟩,
      ← trace j _ (hδ.sub hεsol) hj V ⟨hVp.le,le_rfl⟩] at hh
    exact hh
  · have hV0 : V=0 := by linarith [hV.1]
    subst V
    have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
    have heLog : ∀ i ≤ n,
        ((partialV D)^[i] (fun p => Real.log (Ωδ p))) (u,0)=
          ((partialV D)^[i] (fun p => Real.log (Ωε p))) (u,0) := by
      intro i hi
      have hh := hA2 0 h0 i hi
      rw [Cm232.normal_sub hD i (hld.of_le (by exact_mod_cast hi))
        (hle.of_le (by exact_mod_cast hi)) (htrace 0 h0)] at hh
      simp only [mul_zero,zero_mul] at hh
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hh)
    have hJ := uniqueDiffOn_Icc hT
    have hfδ : ContDiffOn ℝ n (fun t => Ωδ (u,t)) (Icc 0 T) :=
      hδ.comp (contDiffOn_const.prodMk contDiffOn_id) htrace
    have hfε : ContDiffOn ℝ n (fun t => Ωε (u,t)) (Icc 0 T) :=
      hεsol.comp (contDiffOn_const.prodMk contDiffOn_id) htrace
    have hz : Ωδ (u,0)=Ωε (u,0) := by
      have hh := congrArg Real.exp (heLog 0 (Nat.zero_le n))
      simpa only [Function.iterate_zero_apply,Real.exp_log (hpδ _ (htrace 0 h0)),
        Real.exp_log (hpε _ (htrace 0 h0))] using hh
    have hLogJets : ∀ i ≤ n,
        iteratedDerivWithin i (fun t => Real.log (Ωδ (u,t))) (Icc 0 T) 0=
          iteratedDerivWithin i (fun t => Real.log (Ωε (u,t))) (Icc 0 T) 0 := by
      intro i hi
      rw [← Bt233.iterate_partialV_trace hJ hD htrace i (hld.of_le (by exact_mod_cast hi)) 0 h0,
        ← Bt233.iterate_partialV_trace hJ hD htrace i (hle.of_le (by exact_mod_cast hi)) 0 h0]
      exact heLog i hi
    have hJets := Bnc04b.auxiliaryJets_lapseInitial hJ hJ h0 h0 hfδ hfε
      (fun t ht => hpδ (u,t) (htrace t ht)) (fun t ht => hpε (u,t) (htrace t ht)) hz hLogJets
    rw [Cm232.normal_sub hD j (hδ.of_le (by exact_mod_cast hj))
      (hεsol.of_le (by exact_mod_cast hj)) (htrace 0 h0)]
    dsimp only
    rw [Bt233.iterate_partialV_trace hJ hD htrace j (hδ.of_le (by exact_mod_cast hj)) 0 h0,
      Bt233.iterate_partialV_trace hJ hD htrace j (hεsol.of_le (by exact_mod_cast hj)) 0 h0,
      hJets j hj,sub_self]
    simp

end CriticalCollapse.C3Fwd
