module

public import CriticalCollapse.Proofs.BpChainB.Region

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set

/--: the source error in the θ-difference equation. -/
noncomputable def perturbationError (L : ℝ) (E D : Set (ℝ × ℝ))
    (O0 r0 phi0 Ol rl phil : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (L / 2) * (rl q * Model2.renormLapse D Ol rl q - r0 q * Model2.renormLapse E O0 r0 q) *
    Model2.renormDvPhi E r0 phi0 q -
    (1 / 2 : ℝ) * ((Real.sqrt (rl q))⁻¹ * partialU D phil q -
      (Real.sqrt (r0 q))⁻¹ * partialU E phi0 q)

/--: Q is the squared weighted u-integral of Err,
integrated in v. -/
noncomputable def errorIntegral (L u0 : ℝ) (E D : Set (ℝ × ℝ))
    (O0 r0 phi0 Ol rl phil : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..q.2, (∫ u in u0..q.1,
    |perturbationError L E D O0 r0 phi0 Ol rl phil (u, v)| *
      Real.exp (-coneB L u0 E O0 r0 (u, 0))) ^ 2

/--: the source term I in the split of Q. -/
noncomputable def errorTermI (L u0 : ℝ) (E D : Set (ℝ × ℝ))
    (O0 r0 phi0 rl phil : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..q.2, (∫ u in u0..q.1, |u|⁻¹ *
    |Real.sqrt (rl (u, v)) * partialU D phil (u, v) -
      Real.sqrt (r0 (u, v)) * partialU E phi0 (u, v)| *
        Real.exp (-coneB L u0 E O0 r0 (u, 0))) ^ 2

/--: the source term II in the split of Q. -/
noncomputable def errorTermII (L u0 : ℝ) (E : Set (ℝ × ℝ))
    (O0 r0 phi0 rl : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..q.2, (∫ u in u0..q.1, 2 * |u| ^ (-3 / 2 : ℝ) *
    |rl (u, v) - r0 (u, v)| * |partialU E phi0 (u, v)| *
      Real.exp (-coneB L u0 E O0 r0 (u, 0))) ^ 2

/--: the source term III in the split of Q. -/
noncomputable def errorTermIII (L u0 : ℝ) (E D : Set (ℝ × ℝ))
    (O0 r0 phi0 Ol rl : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..q.2, (∫ u in u0..q.1, (L / 2) *
    |rl (u, v) * Model2.renormLapse D Ol rl (u, v) -
      r0 (u, v) * Model2.renormLapse E O0 r0 (u, v)| *
    |Model2.renormDvPhi E r0 phi0 (u, v)| *
      Real.exp (-coneB L u0 E O0 r0 (u, 0))) ^ 2

/-- BP-PERT-b, (4.9): reducing each explicit v-power in Terms I-III to
v^(9/10). This is arithmetic, without any PDE assumptions. -/
theorem error_terms_collect {v F k1 k2 k3 k4 k5 k6 k7 Q I II III : ℝ}
    (hv : 0 ≤ v) (hv1 : v ≤ 1) (hF : 0 ≤ F)
    (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hk3 : 0 ≤ k3) (hk4 : 0 ≤ k4)
    (hk5 : 0 ≤ k5) (hk6 : 0 ≤ k6) (_hk7 : 0 ≤ k7)
    (hQ : Q ≤ 3 * (I + II + III))
    (hI : I ≤ k1 * v ^ (3 / 2 : ℝ) * F)
    (hII : II ≤ (k2 + k3) * v ^ (3 : ℝ) * F)
    (hIII : III ≤ (k4 * v ^ (67 / 20 : ℝ) + k5 * v ^ (59 / 20 : ℝ) +
      k6 * v ^ (7 / 5 : ℝ) + k7 * v ^ (9 / 10 : ℝ)) * F) :
    Q ≤ 3 * (k1 + k2 + k3 + k4 + k5 + k6 + k7) * v ^ (9 / 10 : ℝ) * F := by
  have hpow : ∀ a : ℝ, (9 / 10 : ℝ) ≤ a → v ^ a ≤ v ^ (9 / 10 : ℝ) :=
    fun _ ha => Real.rpow_le_rpow_of_exponent_ge' hv hv1 (by norm_num) ha
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hpow (3 / 2) (by norm_num)) hk1) hF
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hpow 3 (by norm_num)) (add_nonneg hk2 hk3)) hF
  have h4 := mul_le_mul_of_nonneg_left (hpow (67 / 20) (by norm_num)) hk4
  have h5 := mul_le_mul_of_nonneg_left (hpow (59 / 20) (by norm_num)) hk5
  have h6 := mul_le_mul_of_nonneg_left (hpow (7 / 5) (by norm_num)) hk6
  have h3 := mul_le_mul_of_nonneg_right (add_le_add (add_le_add (add_le_add h4 h5) h6) (le_refl (k7 * v ^ (9 / 10 : ℝ)))) hF
  calc
    Q ≤ 3 * (I + II + III) := hQ
    _ ≤ 3 * (k1 * v ^ (9 / 10 : ℝ) * F +
        (k2 + k3) * v ^ (9 / 10 : ℝ) * F +
        (k4 * v ^ (9 / 10 : ℝ) + k5 * v ^ (9 / 10 : ℝ) +
          k6 * v ^ (9 / 10 : ℝ) + k7 * v ^ (9 / 10 : ℝ)) * F) := by
      gcongr
      · exact hI.trans h1
      · exact hII.trans h2
      · exact hIII.trans h3
    _ = _ := by ring

/-- BP-PERT-b, arithmetic assembly of the cited analytic formulas (4.1)-(4.3)
in. This is a helper, not a graph-node export:
the graph's written I bound has a different power from cited formula (4.1).
The coefficient C_b is the exact λ-free expression (4.9). -/
theorem error_bound_of_cited_terms {p : ℕ} (hp : 2 ≤ p) {L u0 A lam : ℝ}
    (hL : 0 < L) (hu0 : u0 < 0) (hA : 0 < A)
    (E D R : Set (ℝ × ℝ)) (O0 r0 phi0 Ol rl phil : ℝ × ℝ → ℝ)
    (hR : ∀ q ∈ R, q.2 ∈ Icc (0 : ℝ) 1) :
    let U := |u0|
    let Q := errorIntegral L u0 E D O0 r0 phi0 Ol rl phil
    let I := errorTermI L u0 E D O0 r0 phi0 rl phil
    let II := errorTermII L u0 E O0 r0 phi0 rl
    let III := errorTermIII L u0 E D O0 r0 phi0 Ol rl
    ∀ (hAnalyticTerms : ∀ q ∈ R,
      Q q ≤ 3 * (I q + II q + III q) ∧
      I q ≤ K5 L U A ^ 2 / (7 * U ^ 2) * q.2 ^ (3 / 2 : ℝ) *
        (lam ^ 2 * q.2 ^ (2 * p + 3 / 2 : ℝ)) ∧
      II q ≤ (185000000000 * L ^ 2 * A ^ 2 * U ^ (-2 : ℝ) * (max 0 (Real.log U) + p) +
        7600000 * L * A ^ 2 * (max 1 U) ^ (1 / 10 : ℝ)) * q.2 ^ (3 : ℝ) *
          (lam ^ 2 * q.2 ^ (2 * p + 3 / 2 : ℝ)) ∧
      III q ≤ (21000000000000000 * L ^ 3 * A ^ 3 * U⁻¹ * q.2 ^ (67 / 20 : ℝ) +
        820000000000 * L ^ 2 * A ^ 3 * U * (max 1 U) ^ (1 / 10 : ℝ) * q.2 ^ (59 / 20 : ℝ) +
        730000000000000 * L ^ 2 * A ^ 2 * q.2 ^ (7 / 5 : ℝ) +
        1640000000000 * L * A ^ 2 * (max 1 U) ^ (1 / 10 : ℝ) * q.2 ^ (9 / 10 : ℝ)) *
          (lam ^ 2 * q.2 ^ (2 * p + 3 / 2 : ℝ))),
    ∀ q ∈ R,
      Q q ≤ Cb p L U A * q.2 ^ (9 / 10 : ℝ) * lam ^ 2 * q.2 ^ (2 * p + 3 / 2 : ℝ) ∧
      Cb p L U A * q.2 ^ (9 / 10 : ℝ) * lam ^ 2 * q.2 ^ (2 * p + 3 / 2 : ℝ) ≤
        Cb p L U A * lam ^ 2 * q.2 ^ (2 * p + 3 / 2 : ℝ) := by
  dsimp only
  intro hAnalyticTerms q hq
  have hv : 0 ≤ q.2 := (hR q hq).1
  have hU : 0 < |u0| := abs_pos.mpr hu0.ne
  have hlog : 0 ≤ max 0 (Real.log |u0|) := le_max_left _ _
  obtain ⟨hQ, hI, hII, hIII⟩ := hAnalyticTerms q hq
  have h := error_terms_collect (hR q hq).1 (hR q hq).2
    (show 0 ≤ lam ^ 2 * q.2 ^ (2 * p + 3 / 2 : ℝ) by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) hQ hI hII hIII
  constructor
  · simpa only [Cb, mul_assoc] using h
  · have hvpow : q.2 ^ (9 / 10 : ℝ) ≤ 1 :=
      Real.rpow_le_one (hR q hq).1 (hR q hq).2 (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hvpow (cb_pos p hL hU hA).le
    have hmul' := mul_le_mul_of_nonneg_right hmul (sq_nonneg lam)
    have hmul'' := mul_le_mul_of_nonneg_right hmul' (Real.rpow_nonneg (hR q hq).1 (2 * p + 3 / 2))
    simpa only [mul_one] using hmul''

end CriticalCollapse.BpChainB
