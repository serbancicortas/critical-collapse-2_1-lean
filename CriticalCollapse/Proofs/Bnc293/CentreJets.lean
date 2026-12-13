module

public import CriticalCollapse.Proofs.LocexJet3.Smooth

@[expose] public section

namespace CriticalCollapse.Bnc293

open Set Finset LocexLean LocexJet2 LocexJet3

/-- Graph node BN-06: the third radial
lapse jet vanishes, by the landed centre recursion at order one. -/
theorem bn06_lapse_three (s : JetSystem) : EqOn (s.W 3) (fun _ => 0) s.I := by
  intro t ht
  have he := s.lapse_rec 1 t ht
  have hw0 := locexJet_constant_first s.lapse_zero ht
  have hw1 := locexJet_constant_first s.lapse_one ht
  have hw00 := locexJet_constant_second s.lapse_zero ht
  have hw11 := locexJet_constant_second s.lapse_one ht
  have hp1 := locexJet_constant_first s.scalar_one ht
  simpa [jetProduct, sum_range_succ, s.lapse_zero ht, s.lapse_one ht,
    s.scalar_one ht, hw0, hw1, hw00, hw11, hp1] using he

/-- Graph node BN-06: the fifth radial
radius jet is the first datum-dependent radius jet. -/
theorem bn06_radius_five (s : JetSystem) :
    EqOn (s.R 5) (fun t => 2 * |s.Λ| *
      (3 * (derivWithin s.F s.I t)^2 + 8 * |s.Λ|)) s.I := by
  obtain ⟨h2,h3,h4⟩ := locexJet_system_radius_low s
  have hw2 := (locexJet_system_second s).1
  intro t ht
  have he := s.radius_rec 3 t ht
  rw [locexJet_constant_second h3 ht] at he
  simp [sum_range_succ, s.radius_zero ht, s.radius_one ht,
    s.lapse_zero ht, s.lapse_one ht, h2 ht, h3 ht, hw2 ht] at he
  nlinarith [he]

/-- Graph node BN-06: the fifth radial
scalar jet is zero; the datum-dependent radius jet is multiplied by phi_1=0. -/
theorem bn06_scalar_five (s : JetSystem) : EqOn (s.P 5) (fun _ => 0) s.I := by
  obtain ⟨h2,h3,h4⟩ := locexJet_system_radius_low s
  have hp3 := locexJet_system_scalar_three s
  intro t ht
  have he := s.scalar_rec 3 t ht
  have hp11 := locexJet_constant_second s.scalar_one ht
  have hp33 := locexJet_constant_second hp3 ht
  have hr2 := locexJet_constant_first h2 ht
  have hr3 := locexJet_constant_first h3 ht
  have hr4 := locexJet_constant_first h4 ht
  norm_num [sum_range_succ, h2 ht, h3 ht, h4 ht, s.scalar_one ht,
    hp3 ht, hp11, hp33, hr2, hr3, hr4] at he
  exact he

/-- Graph node BN-06: the three new
table entries hold for actual locally smooth physical solutions, using only
within-domain derivatives and the landed centre recursion carrier. -/
theorem bn06_physical_high_jets {K : Set (ℝ × ℝ)} {I : Set ℝ}
    (hI : IsOpen I) {Λ : ℝ} {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : CentreJetEquations (radialDomain K) I Λ r W φ F)
    (hr : CentreRegularity K I r (⊤ : ℕ∞))
    (hW : CentreRegularity K I W (⊤ : ℕ∞))
    (hφ : CentreRegularity K I φ (⊤ : ℕ∞)) :
    (∀ t ∈ I, centreJet (radialDomain K) W 3 t = 0) ∧
    (∀ t ∈ I, centreJet (radialDomain K) r 5 t =
      2 * |Λ| * (3 * (derivWithin F I t)^2 + 8 * |Λ|)) ∧
    (∀ t ∈ I, centreJet (radialDomain K) φ 5 t = 0) := by
  let s := jetSystemOfLocal hI h hr hW hφ
  exact ⟨bn06_lapse_three s, bn06_radius_five s, bn06_scalar_five s⟩

end CriticalCollapse.Bnc293
