module

public import CriticalCollapse.Proofs.LocexJet2.Determination

@[expose] public section

namespace CriticalCollapse.LocexJet2

open Set Finset LocexLean

/-- Graph node LOCEX-JET: a constant trace
has zero first temporal derivative on its centre interval. -/
theorem locexJet_constant_first {I : Set ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hf : EqOn f (fun _ => c) I) : EqOn (derivWithin f I) (fun _ => 0) I := by
  intro t ht
  rw [derivWithin_congr hf (hf ht)]
  simp

/-- Graph node LOCEX-JET: a constant trace
has zero second temporal derivative on its centre interval. -/
theorem locexJet_constant_second {I : Set ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hf : EqOn f (fun _ => c) I) :
    EqOn (derivWithin (derivWithin f I) I) (fun _ => 0) I := by
  intro t ht
  exact locexJet_second_of_constant (I := I) (f := f) (c := c) (fun _ h => hf h) ht

/-- Graph node LOCEX-JET: the first five radius
jets of every smooth trace system are 0,1,0,2|Λ|,0. -/
theorem locexJet_system_radius_low (s : JetSystem) :
    EqOn (s.R 2) (fun _ => 0) s.I ∧
    EqOn (s.R 3) (fun _ => 2 * |s.Λ|) s.I ∧
    EqOn (s.R 4) (fun _ => 0) s.I := by
  have h2 : EqOn (s.R 2) (fun _ => 0) s.I := by
    intro t ht
    have he := s.radius_rec 0 t ht
    rw [locexJet_constant_second s.radius_zero ht] at he
    simpa [s.radius_zero ht,jetProduct] using he
  have h3 : EqOn (s.R 3) (fun _ => 2 * |s.Λ|) s.I := by
    intro t ht
    have he := s.radius_rec 1 t ht
    rw [locexJet_constant_second s.radius_one ht] at he
    simpa [sum_range_succ,s.radius_zero ht,s.radius_one ht,s.lapse_zero ht] using he
  have h4 : EqOn (s.R 4) (fun _ => 0) s.I := by
    intro t ht
    have he := s.radius_rec 2 t ht
    rw [locexJet_constant_second h2 ht] at he
    simpa [sum_range_succ,s.radius_zero ht,s.radius_one ht,s.lapse_one ht,h2 ht] using he
  exact ⟨h2,h3,h4⟩

/-- Graph node LOCEX-JET: the second lapse and
scalar jets are (F′)²+2|Λ| and F″/2 on the full centre interval. -/
theorem locexJet_system_second (s : JetSystem) :
    EqOn (s.W 2) (fun t => derivWithin s.F s.I t ^ 2 + 2 * |s.Λ|) s.I ∧
    EqOn (s.P 2) (fun t => iteratedDerivWithin 2 s.F s.I t / 2) s.I := by
  have hP0t : EqOn (derivWithin (s.P 0) s.I) (derivWithin s.F s.I) s.I :=
    fun t ht => derivWithin_congr s.scalar_zero (s.scalar_zero ht)
  have hP0tt : EqOn (derivWithin (derivWithin (s.P 0) s.I) s.I)
      (iteratedDerivWithin 2 s.F s.I) s.I := by
    intro t ht
    rw [derivWithin_congr hP0t (hP0t ht)]
    simp [iteratedDerivWithin_succ]
  constructor
  · intro t ht
    have he := s.lapse_rec 0 t ht
    have hW0t := locexJet_constant_first s.lapse_zero ht
    have hW0tt := locexJet_constant_second s.lapse_zero ht
    simpa [jetProduct,sum_range_succ,s.lapse_zero ht,s.lapse_one ht,
      s.scalar_one ht,hW0t,hW0tt,hP0t ht,pow_two] using he
  · intro t ht
    have he := s.scalar_rec 0 t ht
    norm_num [Finset.sum_range_succ] at he
    rw [hP0tt ht] at he
    linarith

/-- Graph node LOCEX-JET: the third scalar jet
vanishes for every smooth trace system. -/
theorem locexJet_system_scalar_three (s : JetSystem) :
    EqOn (s.P 3) (fun _ => 0) s.I := by
  have hR2 := (locexJet_system_radius_low s).1
  intro t ht
  have he := s.scalar_rec 1 t ht
  have hP1tt := locexJet_constant_second s.scalar_one ht
  have hR2t := locexJet_constant_first hR2 ht
  norm_num [hR2 ht,hR2t,s.scalar_one ht,hP1tt] at he
  exact he

/-- Graph node LOCEX-JET: the fourth scalar
jet is (3/8)F⁗-(|Λ|/2)F″ for every smooth centre trace system. -/
theorem locexJet_system_scalar_four (s : JetSystem) :
    EqOn (s.P 4) (fun t => (3/8 : ℝ)*iteratedDerivWithin 4 s.F s.I t -
      (|s.Λ|/2)*iteratedDerivWithin 2 s.F s.I t) s.I := by
  obtain ⟨hR2,hR3,hR4⟩ := locexJet_system_radius_low s
  have hP2 := (locexJet_system_second s).2
  let p : JetPolynomial := .mul (.rat (1/2)) (.datum 1)
  have hp : EqOn (s.P 2) (p.realize s.toJetParameters) s.I := by
    intro t ht
    simpa [p,JetPolynomial.realize,JetPolynomial.eval,div_eq_mul_inv,mul_comm] using hP2 ht
  have hp' : EqOn (derivWithin (s.P 2) s.I) (p.dt.realize s.toJetParameters) s.I := by
    intro t ht
    rw [derivWithin_congr hp (hp ht)]
    exact locexJet_polynomial_deriv p s.toJetParameters ht
  have hp'' : ∀ t ∈ s.I, derivWithin (derivWithin (s.P 2) s.I) s.I t =
      (1/2 : ℝ)*iteratedDerivWithin 4 s.F s.I t := by
    intro t ht
    rw [derivWithin_congr hp' (hp' ht),locexJet_polynomial_deriv p.dt s.toJetParameters ht]
    norm_num [p,JetPolynomial.realize,JetPolynomial.eval,JetPolynomial.dt]
  intro t ht
  have he := s.scalar_rec 2 t ht
  have hR2t := locexJet_constant_first hR2 ht
  have hR3t := locexJet_constant_first hR3 ht
  have hP0t : EqOn (derivWithin (s.P 0) s.I) (derivWithin s.F s.I) s.I :=
    fun _ ht => derivWithin_congr s.scalar_zero (s.scalar_zero ht)
  have hP0tt : derivWithin (derivWithin (s.P 0) s.I) s.I t =
      iteratedDerivWithin 2 s.F s.I t := by
    rw [derivWithin_congr hP0t (hP0t ht)]
    simp [iteratedDerivWithin_succ]
  simp [sum_range_succ,hR2 ht,hR3 ht,hR4 ht,hR2t,hR3t,s.scalar_one ht,
    hP0tt,hp'' t ht,hP2 ht] at he
  nlinarith

end CriticalCollapse.LocexJet2
