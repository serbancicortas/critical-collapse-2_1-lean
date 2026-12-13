module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Tactic

@[expose] public section
namespace CriticalCollapse.CovRootB

/-- Graph node COV-KAPPA (COVERING L.265–268): a positive base to an
exponent in [0,1] stays between the base and one. -/
theorem covKappa_unitPower {A t : ℝ} (hA : 0 < A) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    min 1 A ≤ A ^ t ∧ A ^ t ≤ max 1 A := by
  rcases le_total A 1 with hsmall | hlarge
  · rw [min_eq_right hsmall, max_eq_left hsmall]
    constructor
    · simpa using Real.rpow_le_rpow_of_exponent_ge hA hsmall ht1
    · exact Real.rpow_le_one hA.le hsmall ht
  · rw [min_eq_left hlarge, max_eq_right hlarge]
    constructor
    · exact Real.one_le_rpow hlarge ht
    · simpa using Real.rpow_le_rpow_of_exponent_le hlarge ht1

/-- Graph node COV-KAPPA (COVERING L.254–268): the explicit constants are
uniform in epsilon and in the cone; this is the numerical power estimate. -/
theorem covKappa_powerBounds {A eps q kappa CE : ℝ}
    (hA : 0 < A) (heps : 0 < eps) (heps1 : eps ≤ 1) (hq : 0 ≤ q)
    (hAlow : kappa / (2 * CE) ≤ A) (hAup : A ≤ 2 * kappa * CE) :
    min 1 (kappa / (2 * CE)) * (4 : ℝ) ^ (-q) ≤
      A ^ (eps * (2 - eps)) * (2 : ℝ) ^ (-q * (2 - eps)) ∧
    A ^ (eps * (2 - eps)) * (2 : ℝ) ^ (-q * (2 - eps)) ≤
      max 1 (2 * kappa * CE) * (2 : ℝ) ^ (-q) := by
  have ht0 : 0 ≤ eps * (2 - eps) := mul_nonneg heps.le (by linarith)
  have ht1 : eps * (2 - eps) ≤ 1 := by nlinarith [sq_nonneg (eps - 1)]
  obtain ⟨hl, hu⟩ := covKappa_unitPower hA ht0 ht1
  have hlA : min 1 (kappa / (2 * CE)) ≤ A ^ (eps * (2 - eps)) :=
    (min_le_min_left 1 hAlow).trans hl
  have huA : A ^ (eps * (2 - eps)) ≤ max 1 (2 * kappa * CE) :=
    hu.trans (max_le_max_left 1 hAup)
  have hfour : (4 : ℝ) ^ (-q) = (2 : ℝ) ^ (-2 * q) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hl2 : (4 : ℝ) ^ (-q) ≤ (2 : ℝ) ^ (-q * (2 - eps)) := by
    rw [hfour]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith
  have hu2 : (2 : ℝ) ^ (-q * (2 - eps)) ≤ (2 : ℝ) ^ (-q) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith
  constructor
  · exact mul_le_mul hlA hl2 (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg hA.le _)
  · exact mul_le_mul huA hu2 (Real.rpow_nonneg (by norm_num) _)
      (le_max_of_le_left (by norm_num))

/-- Graph node COV-KAPPA (COVERING L.262–264): the H7 and H10 rows of
B0-IN51 bound the normalized coefficient. Here x=|u_epsilon|^(c^2),
y=|u_epsilon|^(c^2+2), O is the background squared lapse and rv its outgoing
radius derivative. -/
theorem covKappa_coefficient {x y O rv kappa CE : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hCE : 0 < CE) (hkappa : 0 < kappa)
    (hOlow : CE⁻¹ * x ≤ O) (hOup : O ≤ CE * x)
    (hrlow : (kappa / 4) * y ≤ rv) (hrup : rv ≤ kappa * y) :
    kappa / (2 * CE) ≤ 2 * rv * x / (O * y) ∧
      2 * rv * x / (O * y) ≤ 2 * kappa * CE := by
  have hO : 0 < O := lt_of_lt_of_le (by positivity) hOlow
  have hlo : x ≤ CE * O := by
    have h := mul_le_mul_of_nonneg_left hOlow hCE.le
    simpa [← mul_assoc, hCE.ne'] using h
  constructor
  · apply (le_div_iff₀ (mul_pos hO hy)).2
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (mul_pos (by norm_num) hCE)).2
    have h1 := mul_le_mul_of_nonneg_right hOup (mul_nonneg hkappa.le hy.le)
    have h2 := mul_le_mul_of_nonneg_right hrlow (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hCE.le) hx.le)
    nlinarith
  · apply (div_le_iff₀ (mul_pos hO hy)).2
    have h1 := mul_le_mul_of_nonneg_right hrup hx.le
    have h2 := mul_le_mul_of_nonneg_right hlo (mul_nonneg hkappa.le hy.le)
    nlinarith

/-- Graph node COV-KAPPA (COVERING L.254–268; renormalized outgoing map
extended at manuscript L.2779): H7/H10 of B0-IN51 and the prescribed
u_epsilon give the claimed bounds on every point of the extended interval.
The outgoing derivative is taken within [0,V0]. -/
theorem covKappa_of_inputs {c kappa CE V0 epsBar : ℝ}
    (O rv outgoing : ℝ → ℝ → ℝ)
    (hCE : 0 < CE) (hkappa : 0 < kappa) (hepsBar : epsBar ≤ 1)
    (hB0_IN51 : ∀ eps ∈ Set.Ioc 0 epsBar, ∀ V ∈ Set.Icc 0 V0,
      let u := (2 : ℝ) ^ (-1 / eps)
      (CE⁻¹ * u ^ (c^2) ≤ O eps V ∧ O eps V ≤ CE * u ^ (c^2)) ∧
      (kappa / 4) * u ^ (c^2 + 2) ≤ rv eps V ∧ rv eps V ≤ kappa * u ^ (c^2 + 2))
    (hP2_renormalizedCoordinate : ∀ eps ∈ Set.Ioc 0 epsBar, ∀ V ∈ Set.Icc 0 V0,
      derivWithin (outgoing eps) (Set.Icc 0 V0) V =
        (2 * ((2 : ℝ) ^ (-1 / eps)) ^ (c^2) * rv eps V / O eps V) ^ (eps * (2 - eps))) :
    ∀ eps ∈ Set.Ioc 0 epsBar, ∀ V ∈ Set.Icc 0 V0,
      min 1 (kappa / (2 * CE)) * (4 : ℝ) ^ (-(c^2 + 2)) ≤
        derivWithin (outgoing eps) (Set.Icc 0 V0) V ∧
      derivWithin (outgoing eps) (Set.Icc 0 V0) V ≤
        max 1 (2 * kappa * CE) * (2 : ℝ) ^ (-(c^2 + 2)) := by
  intro eps heps V hV
  let u := (2 : ℝ) ^ (-1 / eps)
  have hu : 0 < u := Real.rpow_pos_of_pos (by norm_num) _
  let x := u ^ (c^2)
  let y := u ^ (c^2 + 2)
  have hx : 0 < x := Real.rpow_pos_of_pos hu _
  have hy : 0 < y := Real.rpow_pos_of_pos hu _
  obtain ⟨⟨hOl, hOu⟩, hrl, hru⟩ := hB0_IN51 eps heps V hV
  have hO : 0 < O eps V := lt_of_lt_of_le (by change 0 < CE⁻¹ * x; positivity) hOl
  let A := 2 * rv eps V * x / (O eps V * y)
  have hcoef := covKappa_coefficient hx hy hCE hkappa hOl hOu hrl hru
  have hA : 0 < A := lt_of_lt_of_le (by positivity) hcoef.1
  have hb := covKappa_powerBounds hA heps.1 (heps.2.trans hepsBar)
    (by positivity : 0 ≤ c^2 + 2) hcoef.1 hcoef.2
  have hbase : 2 * x * rv eps V / O eps V = A * y := by
    dsimp [A]
    field_simp
  have hscale : y ^ (eps * (2 - eps)) = (2 : ℝ) ^ (-(c^2 + 2) * (2 - eps)) := by
    dsimp [y, u]
    rw [← Real.rpow_mul hu.le, ← Real.rpow_mul (by norm_num)]
    congr 1
    field_simp [heps.1.ne']
  rw [hP2_renormalizedCoordinate eps heps V hV]
  change _ ≤ (2 * x * rv eps V / O eps V) ^ (eps * (2 - eps)) ∧ _
  rw [hbase, Real.mul_rpow hA.le hy.le, hscale]
  exact hb

end CriticalCollapse.CovRootB
