module

public import CriticalCollapse.Proofs.AxcEU.CornerResidual

@[expose] public section

namespace CriticalCollapse.AxcEU

open AxcLip AxcK3Verified Set

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 7 L.333-L.337):
the two transport equations of an IF-solution are exactly the affine
bounded-continuous operator equations, with the radius held fixed. -/
theorem ifSystem_affine {e : Edges} {η ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b)
    (Q : Field η) (h : IsIFSystem e ηe Λ U Q) :
    let R := reconstructedRadius he hη hηe U hU hgeo
    U.p = incomingEdge he hη hηe U hU hgeo + pField R Q ∧
      Q = outgoingEdge he hη hηe U hU hgeo + qField R U.p := by
  have hq : Q = qReduced he hη hηe U hU hgeo := by
    ext z
    exact ifSystem_q_eq he hη hηe U hU hgeo Q h z
  have hp : U.p = pReduced he hη hηe U hU hgeo := by
    ext z
    rw [pReduced_apply (Λ := Λ)]
    exact (congrArg (fun v : ℝ × ℝ × ℝ => v.2.2)
      (ifSystem_phi_eq he hη hηe U hU hgeo Q h z)).symm
  constructor
  · rw [hp, hq]
    rfl
  · exact hq

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 7 L.333-L.334):
under J1', the reconstructed radius has a uniformly small compatible
constant-scalar mismatch, relative to either positive radius derivative. -/
theorem reconstructed_corner_mismatch {e : Edges} {η ηe a b E₀ PiBound G p₀ q₀ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b) (hc : b * q₀ = a * p₀) :
    let R := reconstructedRadius he hη hηe U hU hgeo
    let M := 2 * (|p₀| + |q₀|) * ((E₀ + G) * η) / min a b
    ∀ z ∈ quadrant η,
      |p₀ * radiusA η R.r z - q₀ * radiusB η R.r z| ≤ M * radiusA η R.r z ∧
      |q₀ * radiusB η R.r z - p₀ * radiusA η R.r z| ≤ M * radiusB η R.r z := by
  let R := reconstructedRadius he hη hηe U hU hgeo
  have hE : 0 ≤ E₀ := by linarith [he.bound_one]
  have hG : 0 ≤ G := (norm_nonneg U.gr).trans hU.1
  have hm : 0 < min a b := lt_min he.a_pos he.b_pos
  dsimp only
  intro z hz
  have hA : |radiusA η R.r z - a| ≤ (E₀ + G) * η := by
    change |radiusA η (reconstructedR e U) z - a| ≤ _
    rw [reconstructedR_A he hη hηe U hz]
    have hh := coefficientA_slope_bound he hηe hU hz.1 hz.2
    have h1 := mul_le_mul_of_nonneg_left hz.1.2 hG
    have h2 := mul_le_mul_of_nonneg_left hz.2.2 hE
    nlinarith
  have hB : |radiusB η R.r z - b| ≤ (E₀ + G) * η := by
    change |radiusB η (reconstructedR e U) z - b| ≤ _
    rw [reconstructedR_B he hη hηe U hz]
    have hh := coefficientB_slope_bound he hηe hU hz.1 hz.2
    have h1 := mul_le_mul_of_nonneg_left hz.1.2 hE
    have h2 := mul_le_mul_of_nonneg_left hz.2.2 hG
    nlinarith
  have hAl : min a b / 2 ≤ radiusA η R.r z := by
    have hh := (R.bound_A z hz).1
    nlinarith [min_le_left a b, he.a_pos]
  have hBl : min a b / 2 ≤ radiusB η R.r z := by
    have hh := (R.bound_B z hz).1
    nlinarith [min_le_right a b, he.b_pos]
  refine ⟨compatible_coefficient_bound hm (by positivity) hAl hc hA hB, ?_⟩
  have hh := compatible_coefficient_bound (a := b) (b := a) (p₀ := q₀) (q₀ := p₀)
    hm (by positivity : 0 ≤ (E₀ + G) * η) hBl hc.symm hB hA
  simpa only [add_comm] using hh

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 7 L.333-L.337):
if both scalar edge errors are at most E, the IF scalar deviations from
compatible corner values are at most K(E+M), with K independent of eta
and M tending linearly to zero with eta. -/
theorem ifSystem_corner_norm_bound {e : Edges} {η ηe a b E₀ PiBound G Λ E : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b)
    (Q : Field η) (h : IsIFSystem e ηe Λ U Q) (hE : 0 ≤ E)
    (hc : b * e.q₂ 0 = a * e.p₁ 0)
    (hpedge : ∀ x ∈ Icc 0 η, |e.p₁ x - e.p₁ 0| ≤ E)
    (hqedge : ∀ y ∈ Icc 0 η, |e.q₂ y - e.q₂ 0| ≤ E) :
    let γ := slopeGamma a b
    let K := 1 + 3 * (1 + 2 * γ) ^ 2
    let M := 2 * (|e.p₁ 0| + |e.q₂ 0|) * ((E₀ + G) * η) / min a b
    ‖U.p - constantField η (e.p₁ 0)‖ ≤ K * (E + M) ∧
      ‖Q - constantField η (e.q₂ 0)‖ ≤ K * (E + M) := by
  let R := reconstructedRadius he hη hηe U hU hgeo
  let p₀ := e.p₁ 0
  let q₀ := e.q₂ 0
  let M := 2 * (|p₀| + |q₀|) * ((E₀ + G) * η) / min a b
  let γ := slopeGamma a b
  let eP := incomingEdge he hη hηe U hU hgeo
  let eQ := outgoingEdge he hη hηe U hU hgeo
  let cP := constantField η p₀
  let cQ := constantField η q₀
  have hG : 0 ≤ G := (norm_nonneg U.gr).trans hU.1
  have hE₀ : 0 ≤ E₀ := by linarith [he.bound_one]
  have hm : 0 < min a b := lt_min he.a_pos he.b_pos
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hγ : 0 ≤ γ := (by norm_num : (0 : ℝ) ≤ 1).trans (slopeGamma_one_le he.a_pos he.b_pos)
  have hmis := reconstructed_corner_mismatch he hη hηe U hU hgeo hc
  have hp : ‖cP - eP - pField R cQ‖ ≤ E + M := by
    apply (BoundedContinuousFunction.norm_le (add_nonneg hE hM)).mpr
    intro z
    change |p₀ - Real.sqrt (e.r₁ z.1.1 / reconstructedR e U z.1) * e.p₁ z.1.1 -
      pField R cQ z| ≤ _
    have hh := vertical_corner_residual R hE hM z (e.p₁ z.1.1) (hpedge _ z.2.1.1)
      (fun t ht => (hmis (z.1.1, t) ⟨z.2.1.1, ⟨ht.1.le, ht.2.le.trans z.2.1.2.2⟩⟩).1)
    change |p₀ - Real.sqrt (reconstructedR e U (z.1.1, 0) / reconstructedR e U z.1) *
      e.p₁ z.1.1 - pField R cQ z| ≤ E + M at hh
    rw [(reconstructedR_edges he U z.1.1 z.1.2).1] at hh
    exact hh
  have hq : ‖cQ - eQ - qField R cP‖ ≤ E + M := by
    apply (BoundedContinuousFunction.norm_le (add_nonneg hE hM)).mpr
    intro z
    change |q₀ - Real.sqrt (e.r₂ z.1.2 / reconstructedR e U z.1) * e.q₂ z.1.2 -
      qField R cP z| ≤ _
    have hh := horizontal_corner_residual R hE hM z (e.q₂ z.1.2) (hqedge _ z.2.1.2)
      (fun t ht => (hmis (t, z.1.2) ⟨⟨ht.1.le, ht.2.le.trans z.2.1.1.2⟩, z.2.1.2⟩).2)
    change |q₀ - Real.sqrt (reconstructedR e U (0, z.1.2) / reconstructedR e U z.1) *
      e.q₂ z.1.2 - qField R cP z| ≤ E + M at hh
    rw [(reconstructedR_edges he U z.1.1 z.1.2).2] at hh
    exact hh
  have haff := ifSystem_affine he hη hηe U hU hgeo Q h
  have hloop := corner_loop_bound R hγ (le_max_left _ _) (le_max_right _ _)
    U.p Q eP eQ cP cQ haff.1 haff.2
  have hP : ‖U.p - cP‖ ≤ 3 * (1 + 2 * γ) * (E + M) := by
    have hmul := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2 * γ)
    nlinarith [hloop.1]
  have hQ : ‖Q - cQ‖ ≤ (1 + 6 * γ * (1 + 2 * γ)) * (E + M) := by
    have hmul := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ 2 * γ)
    nlinarith [hloop.2]
  have hfactorP : 3 * (1 + 2 * γ) ≤ 1 + 3 * (1 + 2 * γ) ^ 2 := by nlinarith
  have hfactorQ : 1 + 6 * γ * (1 + 2 * γ) ≤ 1 + 3 * (1 + 2 * γ) ^ 2 := by nlinarith
  exact ⟨hP.trans (mul_le_mul_of_nonneg_right hfactorP (add_nonneg hE hM)),
    hQ.trans (mul_le_mul_of_nonneg_right hfactorQ (add_nonneg hE hM))⟩

end CriticalCollapse.AxcEU
