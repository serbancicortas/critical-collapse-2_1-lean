module

public import CriticalCollapse.Proofs.Bnc293.CentreJets

@[expose] public section

namespace CriticalCollapse.Bnc293

open Set Finset LocexLean LocexJet2

/-- The outgoing centre jet of a radial jet table: the binomial formula
, with d_v=(d_t+d_rho)/2. All temporal
derivatives are taken within the centre interval. -/
noncomputable def outgoingCentreJet (I : Set ℝ) (J : ℕ → ℝ → ℝ)
    (j : ℕ) (t : ℝ) : ℝ :=
  (1/2 : ℝ)^j * ∑ k ∈ range (j+1),
    (j.choose k : ℝ) * iteratedDerivWithin (j-k) (J k) I t

/-- Graph node BN-06: rescaling the
datum rescales every radial scalar jet through order five. -/
theorem bn06_scalar_radial_scaling (s₀ s₁ : JetSystem) (q : ℝ)
    (hI : s₁.I = s₀.I) (hΛ : s₁.Λ = s₀.Λ)
    (hF : EqOn s₁.F (fun t => q * s₀.F t) s₀.I) :
    ∀ k ≤ 5, EqOn (s₁.P k) (fun t => q * s₀.P k t) s₀.I := by
  have hd (j : ℕ) (t : ℝ) (ht : t ∈ s₀.I) :
      iteratedDerivWithin j s₁.F s₁.I t =
        q * iteratedDerivWithin j s₀.F s₀.I t := by
    rw [hI, iteratedDerivWithin_congr hF ht, iteratedDerivWithin_const_mul_field]
  intro k hk t ht
  change s₁.P k t = q * s₀.P k t
  have ht₁ : t ∈ s₁.I := hI.symm ▸ ht
  interval_cases k
  · rw [s₁.scalar_zero ht₁, s₀.scalar_zero ht, hF ht]
  · rw [s₁.scalar_one ht₁, s₀.scalar_one ht, mul_zero]
  · rw [(locexJet_system_second s₁).2 ht₁,
      (locexJet_system_second s₀).2 ht]
    dsimp only
    rw [hd 2 t ht]
    ring
  · rw [locexJet_system_scalar_three s₁ ht₁,
      locexJet_system_scalar_three s₀ ht, mul_zero]
  · rw [locexJet_system_scalar_four s₁ ht₁,
      locexJet_system_scalar_four s₀ ht]
    dsimp only
    rw [hd 4 t ht, hd 2 t ht, hΛ]
    ring
  · rw [bn06_scalar_five s₁ ht₁, bn06_scalar_five s₀ ht, mul_zero]

/-- Graph node BN-06: the first five
radial radius jets are independent of the datum. -/
theorem bn06_radius_radial_agreement (s₀ s₁ : JetSystem)
    (hI : s₁.I = s₀.I) (hΛ : s₁.Λ = s₀.Λ) :
    ∀ k ≤ 4, EqOn (s₁.R k) (s₀.R k) s₀.I := by
  obtain ⟨ha₂,ha₃,ha₄⟩ := locexJet_system_radius_low s₀
  obtain ⟨hb₂,hb₃,hb₄⟩ := locexJet_system_radius_low s₁
  intro k hk t ht
  have ht₁ : t ∈ s₁.I := hI.symm ▸ ht
  interval_cases k
  · rw [s₁.radius_zero ht₁, s₀.radius_zero ht]
  · rw [s₁.radius_one ht₁, s₀.radius_one ht]
  · rw [hb₂ ht₁, ha₂ ht]
  · rw [hb₃ ht₁, ha₃ ht, hΛ]
  · rw [hb₄ ht₁, ha₄ ht]

/-- Graph node BN-06: scalar agreement
of radial jet functions implies agreement of all their outgoing centre jets. -/
theorem bn06_scalar_outgoing_scaling (s₀ s₁ : JetSystem) (q : ℝ)
    (hI : s₁.I = s₀.I) (hΛ : s₁.Λ = s₀.Λ)
    (hF : EqOn s₁.F (fun t => q * s₀.F t) s₀.I) :
    ∀ j ≤ 5, ∀ t ∈ s₀.I,
      outgoingCentreJet s₁.I s₁.P j t = q * outgoingCentreJet s₀.I s₀.P j t := by
  intro j hj t ht
  unfold outgoingCentreJet
  rw [hI]
  have he : ∀ k ∈ range (j+1),
      iteratedDerivWithin (j-k) (s₁.P k) s₀.I t =
        q * iteratedDerivWithin (j-k) (s₀.P k) s₀.I t := by
    intro k hk
    rw [iteratedDerivWithin_congr
      (bn06_scalar_radial_scaling s₀ s₁ q hI hΛ hF k (by have := mem_range.mp hk; omega)) ht,
      iteratedDerivWithin_const_mul_field]
  rw [Finset.sum_congr rfl (fun k hk => congrArg
    (fun z : ℝ => (j.choose k : ℝ) * z) (he k hk))]
  simp_rw [mul_left_comm ( _ : ℝ) q]
  rw [← Finset.mul_sum]
  ring

/-- Graph node BN-06: pure outgoing
radius jets through order four are independent of the centre datum. -/
theorem bn06_radius_outgoing_agreement (s₀ s₁ : JetSystem)
    (hI : s₁.I = s₀.I) (hΛ : s₁.Λ = s₀.Λ) :
    ∀ j ≤ 4, ∀ t ∈ s₀.I,
      outgoingCentreJet s₁.I s₁.R j t = outgoingCentreJet s₀.I s₀.R j t := by
  intro j hj t ht
  unfold outgoingCentreJet
  rw [hI]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [iteratedDerivWithin_congr (bn06_radius_radial_agreement s₀ s₁ hI hΛ k
    (by have := mem_range.mp hk; omega)) ht]

/-- Graph node BN-06: all lower temporal
terms in the fifth outgoing radius jet vanish, leaving r_5/32. -/
theorem bn06_radius_outgoing_five (s : JetSystem) {t : ℝ} (ht : t ∈ s.I) :
    outgoingCentreJet s.I s.R 5 t =
      (|s.Λ|/16) * (3 * (derivWithin s.F s.I t)^2 + 8 * |s.Λ|) := by
  obtain ⟨h2,h3,h4⟩ := locexJet_system_radius_low s
  unfold outgoingCentreJet
  simp only [sum_range_succ]
  rw [iteratedDerivWithin_congr s.radius_zero ht,
    iteratedDerivWithin_congr s.radius_one ht,
    iteratedDerivWithin_congr h2 ht, iteratedDerivWithin_congr h3 ht,
    iteratedDerivWithin_congr h4 ht]
  norm_num [iteratedDerivWithin_const, bn06_radius_five s ht]
  ring

end CriticalCollapse.Bnc293
