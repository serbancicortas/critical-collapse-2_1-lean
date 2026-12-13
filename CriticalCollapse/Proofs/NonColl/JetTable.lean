module

public import CriticalCollapse.Proofs.LocexJet2.LowJets
public import CriticalCollapse.Proofs.NonColl.SeamTransport
public import CriticalCollapse.Section3.PhiCenterLog

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Finset LocexJet2 LocexLean

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(BRANCH-NEGATIVE §3.4): the missing fifth scalar, third lapse and fifth
radius entries of the centre-jet table follow from the landed recursion.
These are the actual radial jets in the landed JetSystem carrier. -/
theorem nonCollapsingDataDefinition_centreJetTable (s : JetSystem) :
    EqOn (s.P 5) (fun _ => 0) s.I ∧
    EqOn (s.W 3) (fun _ => 0) s.I ∧
    EqOn (s.R 5)
      (fun t => 2 * |s.Λ| * (3 * derivWithin s.F s.I t ^ 2 + 8 * |s.Λ|)) s.I := by
  obtain ⟨hR2,hR3,hR4⟩ := locexJet_system_radius_low s
  have hP3 := locexJet_system_scalar_three s
  have hW2 := (locexJet_system_second s).1
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have he := s.scalar_rec 3 t ht
    have hP3tt := locexJet_constant_second hP3 ht
    have hP1tt := locexJet_constant_second s.scalar_one ht
    have hR2t := locexJet_constant_first hR2 ht
    have hR3t := locexJet_constant_first hR3 ht
    have hR4t := locexJet_constant_first hR4 ht
    norm_num [sum_range_succ, hR2 ht, hR3 ht, hR4 ht, hP3 ht,
      s.scalar_one ht, hP3tt, hP1tt, hR2t, hR3t, hR4t] at he
    exact he
  · intro t ht
    have he := s.lapse_rec 1 t ht
    have hW0t := locexJet_constant_first s.lapse_zero ht
    have hW1t := locexJet_constant_first s.lapse_one ht
    have hW0tt := locexJet_constant_second s.lapse_zero ht
    have hW1tt := locexJet_constant_second s.lapse_one ht
    have hP1t := locexJet_constant_first s.scalar_one ht
    simpa [sum_range_succ, jetProduct, s.lapse_zero ht, s.lapse_one ht,
      s.scalar_one ht, hW0t, hW1t, hW0tt, hW1tt, hP1t] using he
  · intro t ht
    have he := s.radius_rec 3 t ht
    rw [locexJet_constant_second hR3 ht] at he
    simp [sum_range_succ, s.radius_zero ht, s.radius_one ht,
      s.lapse_zero ht, s.lapse_one ht, hR2 ht, hR3 ht, hW2 ht] at he
    nlinarith

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(BN-06(i),(ii)): through radial order five the scalar jets are linear
in the centre datum, whereas radius jets through order four are datum
independent. This proves the rescaling part of the source jet computation
from the landed recursion, rather than assuming the jet table. -/
theorem nonCollapsingDataDefinition_scaledCentreJets
    (s e : JetSystem) (A : ℝ) (hI : e.I = s.I) (hΛ : e.Λ = s.Λ)
    (hF : e.F = fun t => A * s.F t) :
    (∀ j ≤ 5, ∀ t ∈ s.I, e.P j t = A * s.P j t) ∧
    (∀ j ≤ 4, ∀ t ∈ s.I, e.R j t = s.R j t) := by
  have hradS := locexJet_system_radius_low s
  have hradE := locexJet_system_radius_low e
  have hsecS := locexJet_system_second s
  have hsecE := locexJet_system_second e
  have h3S := locexJet_system_scalar_three s
  have h3E := locexJet_system_scalar_three e
  have h4S := locexJet_system_scalar_four s
  have h4E := locexJet_system_scalar_four e
  have h5S := (nonCollapsingDataDefinition_centreJetTable s).1
  have h5E := (nonCollapsingDataDefinition_centreJetTable e).1
  have hD (j : ℕ) (t : ℝ) :
      iteratedDerivWithin j e.F e.I t = A * iteratedDerivWithin j s.F s.I t := by
    rw [hI, hF]
    exact iteratedDerivWithin_const_mul_field A s.F
  constructor
  · intro j hj t ht
    have hte : t ∈ e.I := hI.symm ▸ ht
    interval_cases j
    · rw [e.scalar_zero hte, s.scalar_zero ht, hF]
    · rw [e.scalar_one hte, s.scalar_one ht, mul_zero]
    · rw [hsecE.2 hte, hsecS.2 ht]
      dsimp only
      rw [hD]; ring
    · rw [h3E hte, h3S ht, mul_zero]
    · rw [h4E hte, h4S ht]
      dsimp only
      rw [hD, hD, hΛ]; ring
    · rw [h5E hte, h5S ht, mul_zero]
  · intro j hj t ht
    have hte : t ∈ e.I := hI.symm ▸ ht
    interval_cases j
    · rw [e.radius_zero hte, s.radius_zero ht]
    · rw [e.radius_one hte, s.radius_one ht]
    · rw [hradE.1 hte, hradS.1 ht]
    · rw [hradE.2.1 hte, hradS.2.1 ht, hΛ]
    · rw [hradE.2.2 hte, hradS.2.2 ht]

/-- The outgoing centre-jet formula of BRANCH-NEGATIVE §3.4:
in t=(u+v)/2 and rho=(v-u)/2, d_v=(d_t+d_rho)/2. J k
is the kth radial jet, so this is 2^(-j) times the binomial sum
of its temporal derivatives. All temporal derivatives are within I. -/
noncomputable def outgoingCentreJet (I : Set ℝ) (J : ℕ → ℝ → ℝ)
    (j : ℕ) (t : ℝ) : ℝ :=
  ((2 : ℝ)^j)⁻¹ * ∑ k ∈ range (j+1),
    (j.choose k : ℝ) * iteratedDerivWithin (j-k) (J k) I t

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(BN-06(i),(ii)): the binomial outgoing centre scalar jets scale through
order five and the outgoing radius jets agree through order four.
The radial recursion and every temporal differentiation are discharged. -/
theorem nonCollapsingDataDefinition_scaledOutgoingJets
    (s e : JetSystem) (A : ℝ) (hI : e.I = s.I) (hΛ : e.Λ = s.Λ)
    (hF : e.F = fun t => A * s.F t) :
    (∀ j ≤ 5, ∀ t ∈ s.I,
      outgoingCentreJet e.I e.P j t = A * outgoingCentreJet s.I s.P j t) ∧
    (∀ j ≤ 4, ∀ t ∈ s.I,
      outgoingCentreJet e.I e.R j t = outgoingCentreJet s.I s.R j t) := by
  obtain ⟨hscalar, hradius⟩ :=
    nonCollapsingDataDefinition_scaledCentreJets s e A hI hΛ hF
  constructor
  · intro j hj t ht
    unfold outgoingCentreJet
    rw [hI]
    have hsum : (∑ k ∈ range (j+1), (j.choose k : ℝ) *
        iteratedDerivWithin (j-k) (e.P k) s.I t) =
        A * ∑ k ∈ range (j+1), (j.choose k : ℝ) *
          iteratedDerivWithin (j-k) (s.P k) s.I t := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      have hk5 : k ≤ 5 := by have := mem_range.mp hk; omega
      rw [iteratedDerivWithin_congr (hscalar k hk5) ht,
        iteratedDerivWithin_const_mul_field A (s.P k)]
      ring
    rw [hsum]
    ring
  · intro j hj t ht
    unfold outgoingCentreJet
    rw [hI]
    congr 1
    apply sum_congr rfl
    intro k hk
    have hk4 : k ≤ 4 := by have := mem_range.mp hk; omega
    rw [iteratedDerivWithin_congr (hradius k hk4) ht]

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(BN-06(iv)): the fifth outgoing radius jet computed from the landed
recursion has the explicit source value; all temporal terms vanish. -/
theorem nonCollapsingDataDefinition_outgoingRadiusFive
    (s : JetSystem) {t : ℝ} (ht : t ∈ s.I) :
    outgoingCentreJet s.I s.R 5 t =
      2 * |s.Λ| * (3 * derivWithin s.F s.I t ^ 2 + 8 * |s.Λ|) / 32 := by
  obtain ⟨h2,h3,h4⟩ := locexJet_system_radius_low s
  have h5 := (nonCollapsingDataDefinition_centreJetTable s).2.2 ht
  unfold outgoingCentreJet
  simp only [sum_range_succ]
  rw [iteratedDerivWithin_congr s.radius_zero ht,
    iteratedDerivWithin_congr s.radius_one ht,
    iteratedDerivWithin_congr h2 ht,
    iteratedDerivWithin_congr h3 ht,
    iteratedDerivWithin_congr h4 ht]
  norm_num [iteratedDerivWithin_const, iteratedDerivWithin_zero, h5]
  ring

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(BN-06(iv)): the fifth outgoing radius jets of the two recursion
systems have the claimed nonzero mismatch for the logarithmic datum.
This connects the mismatch algebra to recursion-derived outgoing jets. -/
theorem nonCollapsingDataDefinition_outgoingRadiusMismatch
    (s e : JetSystem) {c ε t : ℝ}
    (hI : e.I = s.I) (hΛ : e.Λ = s.Λ)
    (hF : s.F = phiCenterLog c) (hFe : e.F = fun t => (1-ε) * s.F t)
    (ht : t ∈ s.I) (ht0 : t < 0)
    (hΛ0 : s.Λ < 0) (hc : c ≠ 0) (hε : 0 < ε) (hε2 : ε < 2) :
    outgoingCentreJet s.I s.R 5 t - outgoingCentreJet e.I e.R 5 t =
      (3 * |s.Λ| / 16) * ε * (2-ε) * c^2 / t^2 ∧
    outgoingCentreJet s.I s.R 5 t ≠ outgoingCentreJet e.I e.R 5 t := by
  have hte : t ∈ e.I := hI.symm ▸ ht
  have hdatum : derivWithin s.F s.I t = -(c/t) := by
    rw [hF]
    unfold phiCenterLog
    have hd := ((hasDerivAt_id t).neg.log (show -t ≠ 0 by linarith)).const_mul (-c)
    change HasDerivAt (fun u : ℝ => -c * Real.log (-u)) (-c * (-1 / (-t))) t at hd
    rw [hd.hasDerivWithinAt.derivWithin (s.unique_interval t ht)]
    field_simp
  have hdε : derivWithin e.F e.I t = (1-ε) * derivWithin s.F s.I t := by
    rw [hI, hFe, derivWithin_const_mul_field]
  have heq : outgoingCentreJet s.I s.R 5 t - outgoingCentreJet e.I e.R 5 t =
      (3 * |s.Λ| / 16) * ε * (2-ε) * c^2 / t^2 := by
    rw [nonCollapsingDataDefinition_outgoingRadiusFive s ht,
      nonCollapsingDataDefinition_outgoingRadiusFive e hte, hdε, hΛ, hdatum]
    ring
  refine ⟨heq, ?_⟩
  have hpos := nonCollapsingData_fifthRadiusMismatch_pos
    (abs_pos.mpr hΛ0.ne) hc hε hε2 ht0.ne
  intro hsame
  rw [hsame, sub_self] at heq
  linarith

end CriticalCollapse.NonColl
