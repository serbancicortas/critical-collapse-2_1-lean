module

public import CriticalCollapse.Proofs.Ode.RadiusOde
public import CriticalCollapse.Proofs.P52gData.DataCounterexample

@[expose] public section

namespace CriticalCollapse.P52gData

open Set

/-- Graph node P52G-DATAR: edge data are the
degree-k Taylor polynomials from source L.1955–1956 with the amended H3/H12
coefficient bounds. -/
structure EdgeCoefficients (k : ℕ) (ε w C_H : ℝ) where
  logLapse : ℕ → ℝ
  scalar : ℕ → ℝ
  logLapse_bound : ∀ j, 1 ≤ j → j ≤ k → |logLapse j| ≤ C_H * ε ^ (j * w)
  scalar_bound : ∀ j, 1 ≤ j → j ≤ k → |scalar j| ≤ C_H * ε ^ (j * w)

/-- Graph node P52G-DATAR (source L.1955–1956): differentiating a
degree-k Taylor edge datum gives the finite sum of its positive-order
coefficients, with the factorial shifted by one. -/
theorem deriv_taylorPoly_eq_sum (k : ℕ) (c : ℕ → ℝ) (V : ℝ) :
    deriv (Ode.taylorPoly k c) V =
      ∑ j ∈ Finset.range (k + 1),
        if j = 0 then 0 else c j * V ^ (j - 1) / ((j - 1).factorial : ℝ) := by
  classical
  unfold Ode.taylorPoly
  rw [deriv_fun_sum]
  · apply Finset.sum_congr rfl
    intro j hj
    by_cases h : j = 0
    · simp [h]
    · have hjpos : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr h
      rw [deriv_div_const, deriv_const_mul_field, deriv_pow_field]
      simp only [h, ite_false]
      have hfac : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
        have hj' : j = (j - 1) + 1 := by omega
        rw [hj', Nat.factorial_succ]
        norm_cast
      rw [hfac]
      have hjne : (j : ℝ) ≠ 0 := by exact_mod_cast h
      field_simp
  · intro j hj
    fun_prop

/-- Graph node P52G-DATAR (source L.1955–1956): the first outgoing
derivative of a Taylor edge datum at the corner is its first Taylor coefficient. -/
theorem deriv_taylorPoly_at_zero (k : ℕ) (c : ℕ → ℝ) (hk : 1 ≤ k) :
    deriv (Ode.taylorPoly k c) 0 = c 1 := by
  rw [deriv_taylorPoly_eq_sum]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro j hj hjne
    by_cases hz : j = 0
    · simp [hz]
    · have htwo : 2 ≤ j := by omega
      have hjm : j - 1 ≠ 0 := by omega
      simp [hz, hjm]
  · intro hmem
    have hone : 1 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    exact (hmem hone).elim

/-- Graph node P52G-DATAR: the amended H3/H12
coefficient assumptions control the first outgoing derivative of each Taylor
datum uniformly on the unit edge. The factor `k+1` depends only on k. -/
theorem deriv_taylorPoly_bound (k : ℕ) (c : ℕ → ℝ) {ε w C_H V : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hw : 0 ≤ w) (hCH : 0 ≤ C_H)
    (hcoef : ∀ j, 1 ≤ j → j ≤ k → |c j| ≤ C_H * ε ^ (j * w))
    (hV : V ∈ Icc 0 1) :
    |deriv (Ode.taylorPoly k c) V| ≤ (k + 1) * C_H * ε ^ w := by
  classical
  rw [deriv_taylorPoly_eq_sum]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      |(if j = 0 then 0 else c j * V ^ (j - 1) / ((j - 1).factorial : ℝ))| ≤
        C_H * ε ^ w := by
    intro j hj
    by_cases hj0 : j = 0
    · simp [hj0]
      positivity
    · have hjpos : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
      have hjle : j ≤ k := by
        have := Finset.mem_range.mp hj
        omega
      have hcoefj := hcoef j hjpos hjle
      have hjposR : (1 : ℝ) ≤ j := by exact_mod_cast hjpos
      have hexp : w ≤ (j : ℝ) * w := by nlinarith [mul_le_mul_of_nonneg_right hjposR hw]
      have hsmall : ε ^ (j * w) ≤ ε ^ w :=
        Real.rpow_le_rpow_of_exponent_ge hε hε1 hexp
      have hVpow : |V ^ (j - 1)| ≤ 1 := by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg V) (abs_le.mpr ⟨by linarith [hV.1], by linarith [hV.2]⟩)
      have hden : 1 ≤ ((j - 1).factorial : ℝ) := by
        exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos (j - 1))
      rw [ite_eq_right hj0]
      rw [abs_div, abs_mul]
      have hnum : |c j| * |V ^ (j - 1)| ≤ C_H * ε ^ (j * w) := by
        calc
          |c j| * |V ^ (j - 1)| ≤ |c j| * 1 := mul_le_mul_of_nonneg_left hVpow (abs_nonneg _)
          _ = |c j| := mul_one _
          _ ≤ C_H * ε ^ (j * w) := hcoefj
      have hdenpos : 0 < ((j - 1).factorial : ℝ) := by positivity
      have hdiv : (|c j| * |V ^ (j - 1)|) / ((j - 1).factorial : ℝ) ≤
          C_H * ε ^ (j * w) := by
        rw [div_le_iff₀ hdenpos]
        have hRHS : 0 ≤ C_H * ε ^ (j * w) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hden hRHS]
      simpa only [abs_of_pos hdenpos] using
        hdiv.trans (mul_le_mul_of_nonneg_left hsmall hCH)
  calc
    |∑ j ∈ Finset.range (k + 1), if j = 0 then 0 else
        c j * V ^ (j - 1) / ((j - 1).factorial : ℝ)|
        ≤ ∑ j ∈ Finset.range (k + 1), C_H * ε ^ w := by
          calc
            |∑ j ∈ Finset.range (k + 1), if j = 0 then 0 else
                c j * V ^ (j - 1) / ((j - 1).factorial : ℝ)|
                ≤ ∑ j ∈ Finset.range (k + 1),
                    |if j = 0 then 0 else c j * V ^ (j - 1) / ((j - 1).factorial : ℝ)| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j ∈ Finset.range (k + 1), C_H * ε ^ w :=
                  Finset.sum_le_sum fun j hj => hterm j hj
    _ = (k + 1) * C_H * ε ^ w := by simp [mul_assoc, mul_left_comm, mul_comm]

/-- Graph node P52G-DATAR: the H3/H12
coefficient hypotheses imply the first derivative bounds for both Taylor edge
data on `0 ≤ V ≤ 1`. -/
theorem EdgeCoefficients.derivative_bounds {k : ℕ} {ε w C_H V : ℝ}
    (d : EdgeCoefficients k ε w C_H)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hw : 0 ≤ w) (hCH : 0 ≤ C_H)
    (hV : V ∈ Icc 0 1) :
    |deriv (Ode.taylorPoly k d.logLapse) V| ≤ (k + 1) * C_H * ε ^ w ∧
    |deriv (Ode.taylorPoly k d.scalar) V| ≤ (k + 1) * C_H * ε ^ w := by
  constructor
  · exact deriv_taylorPoly_bound k d.logLapse hε hε1 hw hCH d.logLapse_bound hV
  · exact deriv_taylorPoly_bound k d.scalar hε hε1 hw hCH d.scalar_bound hV

/-- Graph node P52G-DATAR: integrating the
first-derivative estimate gives the zeroth-order Taylor-data increment bound,
the `i=0` instance of clause (iv). -/
theorem taylor_increment_bound (k : ℕ) (c : ℕ → ℝ) {ε w C_H V : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hw : 0 ≤ w) (hCH : 0 ≤ C_H)
    (hcoef : ∀ j, 1 ≤ j → j ≤ k → |c j| ≤ C_H * ε ^ (j * w))
    (hV : V ∈ Icc 0 1) :
    |Ode.taylorPoly k c V - Ode.taylorPoly k c 0| ≤
      ((k + 1) * C_H * ε ^ w) * V := by
  have hderiv : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖deriv (Ode.taylorPoly k c) x‖ ≤ (k + 1) * C_H * ε ^ w := by
    intro x hx
    rw [Real.norm_eq_abs]
    exact deriv_taylorPoly_bound k c hε hε1 hw hCH hcoef hx
  have hdiff : ∀ x ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (Ode.taylorPoly k c) x := by
    intro x hx
    exact ((Ode.contDiff_taylorPoly k c).differentiable (by simp)).differentiableAt
  have hconv : Convex ℝ (Icc (0 : ℝ) 1) := convex_Icc (𝕜 := ℝ) (β := ℝ) 0 1
  have h := hconv.norm_image_sub_le_of_norm_deriv_le hdiff hderiv
      ⟨le_rfl, zero_le_one⟩ hV
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  simpa [abs_of_nonneg hV.1] using h

/-- Graph node P52G-DATAR: the zeroth-order
instances of the lapse and scalar Taylor-difference bounds in clause (iv). -/
theorem EdgeCoefficients.increment_bounds {k : ℕ} {ε w C_H V : ℝ}
    (d : EdgeCoefficients k ε w C_H) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hw : 0 ≤ w) (hCH : 0 ≤ C_H) (hV : V ∈ Icc 0 1) :
    |Ode.taylorPoly k d.logLapse V - Ode.taylorPoly k d.logLapse 0| ≤
      ((k + 1) * C_H * ε ^ w) * V ∧
    |Ode.taylorPoly k d.scalar V - Ode.taylorPoly k d.scalar 0| ≤
      ((k + 1) * C_H * ε ^ w) * V := by
  constructor
  · exact taylor_increment_bound k d.logLapse hε hε1 hw hCH d.logLapse_bound hV
  · exact taylor_increment_bound k d.scalar hε hε1 hw hCH d.scalar_bound hV

/-- Graph node P52G-DATAR (source L.1955–1956): every within-domain
Taylor jet of the polynomial edge datum at `V=0` equals its prescribed
coefficient. This is the polynomial part of clause (iii). -/
theorem iteratedTaylor_at_zero (k : ℕ) (c : ℕ → ℝ) {m : ℕ} (hm : m ≤ k) :
    iteratedDeriv m (Ode.taylorPoly k c) 0 = c m := by
  classical
  unfold Ode.taylorPoly
  rw [iteratedDeriv_fun_sum]
  · rw [Finset.sum_eq_single m]
    · have hterm : (fun V : ℝ => c m * V ^ m / (m.factorial : ℝ)) =
          fun V => (c m / (m.factorial : ℝ)) * V ^ m := by
        funext V
        ring
      rw [hterm, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
      simp only [ite_true]
      have hfac : (m.factorial : ℝ) ≠ 0 := by positivity
      field_simp
    · intro j hj hjne
      have hterm : (fun V : ℝ => c j * V ^ j / (j.factorial : ℝ)) =
          fun V => (c j / (j.factorial : ℝ)) * V ^ j := by
        funext V
        ring
      rw [hterm, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
      have hmj : m ≠ j := Ne.symm hjne
      simp [hmj]
    · intro hmem
      have hbound : m ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      exact (hmem hbound).elim
  · intro j hj
    fun_prop

/-- Graph node P52G-DATAR (source L.1955–1956): the m-th derivative
of a Taylor edge polynomial is its finite differentiated Taylor sum. -/
theorem iteratedTaylor_formula (k m : ℕ) (c : ℕ → ℝ) (V : ℝ) :
    iteratedDeriv m (Ode.taylorPoly k c) V =
      ∑ j ∈ Finset.range (k + 1),
        c j * (j.descFactorial m : ℝ) * V ^ (j - m) / (j.factorial : ℝ) := by
  classical
  unfold Ode.taylorPoly
  rw [iteratedDeriv_fun_sum]
  · apply Finset.sum_congr rfl
    intro j hj
    have hterm : (fun x : ℝ => c j * x ^ j / (j.factorial : ℝ)) =
        fun x => (c j / (j.factorial : ℝ)) * x ^ j := by
      funext x
      ring
    rw [hterm, iteratedDeriv_const_mul_field, iteratedDeriv_pow]
    ring
  · intro j hj
    fun_prop

/-- Graph node P52G-DATAR: every positive
order derivative of the Taylor edge data obeys the H3/H12 weight on the unit
edge. -/
theorem iteratedTaylor_bound (k : ℕ) (c : ℕ → ℝ) {m : ℕ} {ε w C_H V : ℝ}
    (hm0 : 1 ≤ m) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hw : 0 ≤ w) (hCH : 0 ≤ C_H)
    (hcoef : ∀ j, 1 ≤ j → j ≤ k → |c j| ≤ C_H * ε ^ (j * w))
    (hV : V ∈ Icc 0 1) :
    |iteratedDeriv m (Ode.taylorPoly k c) V| ≤
      (k + 1) * C_H * ε ^ (m * w) := by
  classical
  rw [iteratedTaylor_formula]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      |c j * (j.descFactorial m : ℝ) * V ^ (j - m) / (j.factorial : ℝ)| ≤
        C_H * ε ^ (m * w) := by
    intro j hj
    have hjle : j ≤ k := by
      have := Finset.mem_range.mp hj
      omega
    by_cases hji : m ≤ j
    · have hjpos : 1 ≤ j := by omega
      have hcoefj := hcoef j hjpos hjle
      have hmexp : m * w ≤ j * w := by
        have hmR : (m : ℝ) ≤ j := by exact_mod_cast hji
        nlinarith [mul_le_mul_of_nonneg_right hmR hw]
      have hsmall : ε ^ (j * w) ≤ ε ^ (m * w) :=
        Real.rpow_le_rpow_of_exponent_ge hε hε1 hmexp
      have hVpow : |V ^ (j - m)| ≤ 1 := by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg V)
          (abs_le.mpr ⟨by linarith [hV.1], by linarith [hV.2]⟩)
      have hfacprodN : (j - m).factorial * j.descFactorial m = j.factorial :=
        Nat.factorial_mul_descFactorial hji
      have hfacprod : ((j - m).factorial : ℝ) * (j.descFactorial m : ℝ) =
          (j.factorial : ℝ) := by exact_mod_cast hfacprodN
      have hfactge : 1 ≤ ((j - m).factorial : ℝ) := by
        exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos (j - m))
      have hdescge : 0 ≤ (j.descFactorial m : ℝ) := by positivity
      have hdesc : (j.descFactorial m : ℝ) ≤ (j.factorial : ℝ) := by
        nlinarith [mul_le_mul_of_nonneg_right hfactge hdescge]
      have hdenpos : 0 < (j.factorial : ℝ) := by positivity
      have hnum : |c j| * (j.descFactorial m : ℝ) * |V ^ (j - m)| ≤
          (C_H * ε ^ (j * w)) * (j.factorial : ℝ) := by
        calc
          |c j| * (j.descFactorial m : ℝ) * |V ^ (j - m)| =
              (|c j| * (j.descFactorial m : ℝ)) * |V ^ (j - m)| := by ring
          _ ≤ |c j| * (j.descFactorial m : ℝ) := by
                simpa [mul_assoc] using mul_le_mul_of_nonneg_left hVpow
                  (mul_nonneg (abs_nonneg (c j)) hdescge)
          _ ≤ (C_H * ε ^ (j * w)) * (j.descFactorial m : ℝ) :=
                mul_le_mul_of_nonneg_right hcoefj hdescge
          _ ≤ (C_H * ε ^ (j * w)) * (j.factorial : ℝ) :=
                mul_le_mul_of_nonneg_left hdesc (by positivity)
      rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hdescge]
      have hdiv : (|c j| * (j.descFactorial m : ℝ) * |V ^ (j - m)|) /
          (j.factorial : ℝ) ≤ C_H * ε ^ (j * w) := by
        rw [div_le_iff₀ hdenpos]
        exact hnum
      simpa only [abs_of_pos hdenpos] using
        hdiv.trans (mul_le_mul_of_nonneg_left hsmall hCH)
    · have hjlt : j < m := Nat.lt_of_not_ge hji
      rw [Nat.descFactorial_of_lt hjlt]
      simp
      positivity
  calc
    |∑ j ∈ Finset.range (k + 1),
        c j * (j.descFactorial m : ℝ) * V ^ (j - m) / (j.factorial : ℝ)|
        ≤ ∑ j ∈ Finset.range (k + 1), C_H * ε ^ (m * w) := by
          calc
            |∑ j ∈ Finset.range (k + 1),
                c j * (j.descFactorial m : ℝ) * V ^ (j - m) / (j.factorial : ℝ)|
                ≤ ∑ j ∈ Finset.range (k + 1),
                    |c j * (j.descFactorial m : ℝ) * V ^ (j - m) /
                      (j.factorial : ℝ)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j ∈ Finset.range (k + 1), C_H * ε ^ (m * w) :=
                  Finset.sum_le_sum fun j hj => hterm j hj
    _ = (k + 1) * C_H * ε ^ (m * w) := by simp [mul_assoc, mul_left_comm, mul_comm]

/-- Graph node P52G-DATAR: the Taylor
increments of every derivative order below k gain a factor of V and one
additional factor `eps^w`. -/
theorem iteratedTaylor_increment_bound (k : ℕ) (c : ℕ → ℝ) {m : ℕ}
    {ε w C_H V : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hw : 0 ≤ w) (hCH : 0 ≤ C_H)
    (hcoef : ∀ j, 1 ≤ j → j ≤ k → |c j| ≤ C_H * ε ^ (j * w))
    (hV : V ∈ Icc 0 1) :
    |iteratedDeriv m (Ode.taylorPoly k c) V -
        iteratedDeriv m (Ode.taylorPoly k c) 0| ≤
      ((k + 1) * C_H * ε ^ ((m + 1) * w)) * V := by
  let f := iteratedDeriv m (Ode.taylorPoly k c)
  have hderiv : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖deriv f x‖ ≤ (k + 1) * C_H * ε ^ ((m + 1) * w) := by
    intro x hx
    rw [show deriv f x = iteratedDeriv (m + 1) (Ode.taylorPoly k c) x by
      dsimp [f]
      rw [iteratedDeriv_succ]]
    rw [Real.norm_eq_abs]
    simpa only [Nat.cast_add, Nat.cast_one] using
      iteratedTaylor_bound k c (m := m + 1) (by omega) hε hε1 hw hCH hcoef hx
  have hdiff : ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f x := by
    intro x hx
    dsimp [f]
    exact ((Ode.contDiff_taylorPoly k c).differentiable_iteratedDeriv m
      (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top m))).differentiableAt
  have hconv : Convex ℝ (Icc (0 : ℝ) 1) := convex_Icc (𝕜 := ℝ) (β := ℝ) 0 1
  have h := hconv.norm_image_sub_le_of_norm_deriv_le hdiff hderiv
      ⟨le_rfl, zero_le_one⟩ hV
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  simpa [f, abs_of_nonneg hV.1] using h

/-- Graph node P52G-DATAR: all positive
outgoing derivatives of the lapse and scalar Taylor data inherit the amended
H12/H3 weights on the unit edge. -/
theorem EdgeCoefficients.iteratedDerivative_bounds {k : ℕ} {ε w C_H V : ℝ}
    (d : EdgeCoefficients k ε w C_H) {m : ℕ} (hm0 : 1 ≤ m)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hw : 0 ≤ w) (hCH : 0 ≤ C_H)
    (hV : V ∈ Icc 0 1) :
    |iteratedDeriv m (Ode.taylorPoly k d.logLapse) V| ≤
        (k + 1) * C_H * ε ^ (m * w) ∧
      |iteratedDeriv m (Ode.taylorPoly k d.scalar) V| ≤
        (k + 1) * C_H * ε ^ (m * w) := by
  exact ⟨iteratedTaylor_bound k d.logLapse hm0 hε hε1 hw hCH d.logLapse_bound hV,
    iteratedTaylor_bound k d.scalar hm0 hε hε1 hw hCH d.scalar_bound hV⟩

/-- Graph node P52G-DATAR: all positive-order
Taylor coefficient differences for the lapse and scalar have the source V
factor and scale on the unit edge. -/
theorem EdgeCoefficients.iteratedIncrement_bounds {k : ℕ} {ε w C_H V : ℝ}
    (d : EdgeCoefficients k ε w C_H) {m : ℕ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hw : 0 ≤ w) (hCH : 0 ≤ C_H)
    (hV : V ∈ Icc 0 1) :
    |iteratedDeriv m (Ode.taylorPoly k d.logLapse) V -
        iteratedDeriv m (Ode.taylorPoly k d.logLapse) 0| ≤
      ((k + 1) * C_H * ε ^ ((m + 1) * w)) * V ∧
    |iteratedDeriv m (Ode.taylorPoly k d.scalar) V -
        iteratedDeriv m (Ode.taylorPoly k d.scalar) 0| ≤
      ((k + 1) * C_H * ε ^ ((m + 1) * w)) * V := by
  exact ⟨iteratedTaylor_increment_bound k d.logLapse hε hε1 hw hCH
      d.logLapse_bound hV,
    iteratedTaylor_increment_bound k d.scalar hε hε1 hw hCH
      d.scalar_bound hV⟩

/-- Graph node P52G-DATAR: the Taylor
polynomials preserve every prescribed positive-order edge jet and hence its
H3/H12 coefficient bound. -/
theorem EdgeCoefficients.jet_bounds {k : ℕ} {ε w C_H : ℝ}
    (d : EdgeCoefficients k ε w C_H) {m : ℕ} (hm0 : 1 ≤ m) (hmk : m ≤ k) :
    iteratedDeriv m (Ode.taylorPoly k d.logLapse) 0 = d.logLapse m ∧
      |iteratedDeriv m (Ode.taylorPoly k d.logLapse) 0| ≤ C_H * ε ^ (m * w) ∧
    iteratedDeriv m (Ode.taylorPoly k d.scalar) 0 = d.scalar m ∧
      |iteratedDeriv m (Ode.taylorPoly k d.scalar) 0| ≤ C_H * ε ^ (m * w) := by
  have hl := iteratedTaylor_at_zero k d.logLapse hmk
  have hp := iteratedTaylor_at_zero k d.scalar hmk
  exact ⟨hl, by rw [hl]; exact d.logLapse_bound m hm0 hmk,
    hp, by rw [hp]; exact d.scalar_bound m hm0 hmk⟩

/-- Graph node P52G-DATAR: H5 plus the
absorbed smallness condition places the initial radius between `eps/4` and
`3 eps/4`, in particular in the source interval `[eps/4, eps]`. -/
theorem datar_initial_radius_bounds {ε w C_H q₀ : ℝ}
    (hε : 0 < ε)
    (hsmall : C_H * ε ^ w ≤ 1 / 4)
    (hH5 : |q₀ - ε / 2| ≤ C_H * ε ^ (w + 1)) :
    ε / 4 ≤ q₀ ∧ q₀ ≤ ε := by
  have hpow : ε ^ (w + 1) = ε ^ w * ε := by
    rw [Real.rpow_add hε w 1, Real.rpow_one]
  rw [hpow] at hH5
  have herror : C_H * (ε ^ w * ε) ≤ ε / 4 := by
    nlinarith [mul_le_mul_of_nonneg_right hsmall hε.le,
      Real.rpow_nonneg hε.le w]
  have hlow : -(ε / 4) ≤ q₀ - ε / 2 := by
    calc
      -(ε / 4) ≤ -(C_H * (ε ^ w * ε)) := by linarith
      _ ≤ q₀ - ε / 2 := (abs_le.mp hH5).1
  have hupp : q₀ - ε / 2 ≤ ε / 4 := (abs_le.mp hH5).2.trans herror
  constructor <;> linarith

/-- Graph node P52G-DATAR: H7 controls the
first outgoing radius datum at the corner by its expected `eps^(w+1)` scale. -/
theorem datar_initial_outgoing_bound {ε w δ C_H κ p₀ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ)
    (hCH : 0 ≤ C_H) (hκ : 0 < κ)
    (hH7 : |p₀ - (κ / 2) * ε ^ (w + 1)| ≤
      C_H * ε ^ (w + 1) * ε ^ δ) :
    |p₀| ≤ (κ / 2 + C_H) * ε ^ (w + 1) := by
  have hsmallpow : ε ^ δ ≤ 1 := Real.rpow_le_one hε.le hε1 hδ
  have hscale : 0 ≤ ε ^ (w + 1) := Real.rpow_nonneg hε.le _
  have herror : C_H * ε ^ (w + 1) * ε ^ δ ≤ C_H * ε ^ (w + 1) := by
    calc
      C_H * ε ^ (w + 1) * ε ^ δ ≤ C_H * ε ^ (w + 1) * 1 :=
        mul_le_mul_of_nonneg_left hsmallpow (mul_nonneg hCH hscale)
      _ = C_H * ε ^ (w + 1) := mul_one _
  have htarget : 0 ≤ (κ / 2) * ε ^ (w + 1) :=
    mul_nonneg (by positivity) hscale
  have hp : |p₀| ≤ |(κ / 2) * ε ^ (w + 1)| +
      |p₀ - (κ / 2) * ε ^ (w + 1)| := by
    calc
      |p₀| = |(p₀ - (κ / 2) * ε ^ (w + 1)) +
          (κ / 2) * ε ^ (w + 1)| := by congr 1; ring
      _ ≤ |p₀ - (κ / 2) * ε ^ (w + 1)| + |(κ / 2) * ε ^ (w + 1)| :=
        abs_add_le _ _
      _ = |(κ / 2) * ε ^ (w + 1)| + |p₀ - (κ / 2) * ε ^ (w + 1)| := by ring
  rw [abs_of_nonneg htarget] at hp
  have hH7' : |p₀ - (κ / 2) * ε ^ (w + 1)| ≤ C_H * ε ^ (w + 1) :=
    hH7.trans herror
  nlinarith [hp, hH7']

end CriticalCollapse.P52gData
