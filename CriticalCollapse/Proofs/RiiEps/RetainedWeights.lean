module

public import CriticalCollapse.Proofs.RiiEps.Weights

@[expose] public section

namespace CriticalCollapse.RiiEps

/-- Graph node RIIE1-D2SHARP (review C-AQ): the saturated retained
middle envelope yields the uniform 377/64 cost after extracting one |V|. -/
theorem retained_saturated_bound {n U W : ℝ} (hn : 4 ≤ n)
    (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 < W)
    (hWU : W ≤ U^((3-1/(2*n))/(2*n))) :
    W^(n-2)*U^(-2*(1-1/(2*n))-9/2) ≤ W*U^(-(377/64 : ℝ)) := by
  have hn0 : 0 < n := by linarith
  have hid : ((3-1/(2*n))/(2*n))*(n-3)-2*(1-1/(2*n))-9/2 =
      -(5+15/(4*n)-3/(4*n^2)) := by field_simp; ring
  have hp : W^(n-2) = W*W^(n-3) := by
    calc
      W^(n-2) = W^((1 : ℝ)+(n-3)) := by congr 1; ring
      _ = W^((1 : ℝ))*W^(n-3) := Real.rpow_add hW _ _
      _ = _ := by rw [Real.rpow_one]
  calc
    _ = W*(W^(n-3)*U^(-2*(1-1/(2*n))-9/2)) := by rw [hp]; ring
    _ ≤ W*((U^((3-1/(2*n))/(2*n)))^(n-3)*U^(-2*(1-1/(2*n))-9/2)) := by
      gcongr
      linarith
    _ = W*U^(-(5+15/(4*n)-3/(4*n^2))) := by
      rw [← Real.rpow_mul hU.le,← Real.rpow_add hU]
      congr 2
      linarith only [hid]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith [saturated_exponent hn])) hW.le

/-- Graph node RIIE1-D2SHARP (review C-AQ): the nonsaturated middle
term uses the lower W threshold, with uniform cost 327/56. -/
theorem retained_nonsaturated_bound {n U W : ℝ} (hn : 4 ≤ n)
    (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 < W)
    (hWU : U^((3-1/(2*n))/(2*n-1)) ≤ W) :
    U^(1-1/(2*n)+3/2)*W^(-5*n+1) ≤ W*U^(-(327/56 : ℝ)) := by
  have hn0 : 0 < n := by linarith
  have hd : 0 < 2*n-1 := by linarith
  have ha : (7/8 : ℝ) ≤ 1-1/(2*n) := by
    have hh : 1/(2*n) ≤ (1/8 : ℝ) := (div_le_iff₀ (by positivity : 0 < 2*n)).mpr (by nlinarith)
    linarith
  have hid : 1-1/(2*n)+3/2+((3-1/(2*n))/(2*n-1))*(-5*n) =
      -(1+5/(1-1/(2*n))-(1-1/(2*n))) := by
    field_simp
    ring
  have hp : W^(-5*n+1) = W*W^(-5*n) := by
    calc
      W^(-5*n+1) = W^((1 : ℝ)+(-5*n)) := by congr 1; ring
      _ = W^((1 : ℝ))*W^(-5*n) := Real.rpow_add hW _ _
      _ = _ := by rw [Real.rpow_one]
  calc
    _ = W*(U^(1-1/(2*n)+3/2)*W^(-5*n)) := by rw [hp]; ring
    _ ≤ W*(U^(1-1/(2*n)+3/2)*(U^((3-1/(2*n))/(2*n-1)))^(-5*n)) := by
      apply mul_le_mul_of_nonneg_left _ hW.le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hWU (by linarith)
    _ = W*U^(-(1+5/(1-1/(2*n))-(1-1/(2*n)))) := by
      rw [← Real.rpow_mul hU.le,← Real.rpow_add hU,hid]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith [nonsaturated_exponent ha])) hW.le

/-- Graph node RIIE1-D2SHARP (review C-AQ): any fixed polynomial in
the logarithmic loss is bounded by an arbitrarily small power loss, with
an explicit coefficient independent of U and epsilon. -/
theorem logarithmic_power_loss {U delta : ℝ} (k : ℕ)
    (hU : 0 < U) (hU1 : U ≤ 1) (hd : 0 < delta) :
    (1+|Real.log U|)^k ≤ (1+1/delta)^k*U^(-delta*(k : ℝ)) := by
  have hl : Real.log U ≤ 0 := Real.log_nonpos hU.le hU1
  have hp1 : 1 ≤ U^(-delta) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hU hU1
      (by linarith : -delta ≤ 0)
  have hx := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hU (-delta))
  rw [Real.log_rpow hU] at hx
  have hbase : 1+|Real.log U| ≤ (1+1/delta)*U^(-delta) := by
    rw [abs_of_nonpos hl]
    apply (mul_le_mul_iff_right₀ hd).mp
    have hh := mul_le_mul_of_nonneg_left hp1 hd.le
    field_simp [hd.ne']
    nlinarith only [hx,hh]
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1+|Real.log U|) hbase k
  have hhpow : (U^(-delta))^k = U^(-delta*(k : ℝ)) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hU.le]
  rw [mul_pow,hhpow] at hh
  exact hh

/-- Graph node RIIE1-D2SHARP (review C-AQ): all fixed logarithmic
powers and any loss smaller than the strict 23/64 margin are absorbed into
the printed sharp remainder exponent 25/4. No transport envelope is assumed. -/
theorem retained_log_absorption {q loss : ℝ} (k : ℕ)
    (hq : q ≤ (377/64 : ℝ)) (hloss : loss < (23/64 : ℝ)) :
    ∃ C > 0, ∀ U : ℝ, 0 < U → U ≤ 1 →
      U^(-q-loss)*(1+|Real.log U|)^k ≤ C*U^(-(25/4 : ℝ)) := by
  let delta := (23/64-loss)/((k : ℝ)+1)
  have hd : 0 < delta := by dsimp [delta]; positivity
  have htotal : q+loss+delta*(k : ℝ) ≤ (25/4 : ℝ) := by
    have hid : delta*((k : ℝ)+1) = 23/64-loss := by dsimp [delta]; field_simp
    nlinarith only [hid,hq,hd]
  refine ⟨(1+1/delta)^k,by positivity,?_⟩
  intro U hU hU1
  calc
    _ ≤ U^(-q-loss)*((1+1/delta)^k*U^(-delta*(k : ℝ))) :=
      mul_le_mul_of_nonneg_left (logarithmic_power_loss k hU hU1 hd) (by positivity)
    _ = (1+1/delta)^k*U^(-(q+loss+delta*(k : ℝ))) := by
      rw [mul_left_comm,← Real.rpow_add hU]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)) (by positivity)

end CriticalCollapse.RiiEps
