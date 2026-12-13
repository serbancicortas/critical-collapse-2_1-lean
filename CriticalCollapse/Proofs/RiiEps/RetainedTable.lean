module

public import CriticalCollapse.Proofs.RiiEps.RetainedWeights
public import CriticalCollapse.Proofs.RiiEps.ScalarClosed

@[expose] public section

namespace CriticalCollapse.RiiEps

/-- Graph node RIIE1-D2SHARP (review C-AQ, L.163–176): all the
remaining retained exponents, including the three nonsaturated quotient
costs, obey their stated bounds for every real n>=4. -/
theorem retained_transport_exponents {n : ℝ} (hn : 4 ≤ n) :
    let a := 1-1/(2*n)
    let h := a+2
    1 < n-1-n/h ∧ n-2 ≤ 2*n-2-n/h ∧
    n-2 ≤ 4*n-2-3*n/h ∧ n-2 ≤ 3*n-2-2*n/h ∧
    n-2 ≤ n-2+2*n*(a*(a+1))/h ∧
    7/(2*a)-a-1/2 ≤ (21/8 : ℝ) ∧
    4/a-a ≤ (207/56 : ℝ) ∧ 5/a-2*a ≤ (111/28 : ℝ) := by
  let a := 1-1/(2*n)
  let h := a+2
  have hn0 : 0 < n := by linarith
  have ha : (7/8 : ℝ) ≤ a := by
    dsimp [a]
    have hi : 1/(2*n) ≤ (1/8 : ℝ) :=
      (div_le_iff₀ (by positivity : 0 < 2*n)).mpr (by nlinarith)
    linarith
  have ha0 : 0 < a := by linarith
  have hh : 1 ≤ h := by dsimp [h]; linarith
  have hh0 : 0 < h := by linarith
  have hquot : n/h ≤ n := (div_le_iff₀ hh0).mpr (by nlinarith)
  have hgap := (strip_endpoint_exponents hn).2.2
  have h7 : 7/(2*a) ≤ (4 : ℝ) := (div_le_iff₀ (by positivity : 0 < 2*a)).mpr (by nlinarith)
  have h4 : 4/a ≤ (32/7 : ℝ) := (div_le_iff₀ ha0).mpr (by nlinarith)
  have h5 : 5/a ≤ (40/7 : ℝ) := (div_le_iff₀ ha0).mpr (by nlinarith)
  have hprod : 0 ≤ 2*n*(a*(a+1))/h := by positivity
  change 1 < n-1-n/h ∧ n-2 ≤ 2*n-2-n/h ∧
    n-2 ≤ 4*n-2-3*n/h ∧ n-2 ≤ 3*n-2-2*n/h ∧
    n-2 ≤ n-2+2*n*(a*(a+1))/h ∧
    7/(2*a)-a-1/2 ≤ (21/8 : ℝ) ∧
    4/a-a ≤ (207/56 : ℝ) ∧ 5/a-2*a ≤ (111/28 : ℝ)
  have hhgap : 0 < n-2-n/h := by simpa only [h,a,show 1-1/(2*n)+2 = 3-1/(2*n) by ring] using hgap
  refine ⟨by linarith,by linarith,?_,?_,by linarith,by linarith,by linarith,by linarith⟩
  · have he : 3*n/h = 3*(n/h) := by ring
    linarith
  · have he : 2*n/h = 2*(n/h) := by ring
    linarith

/-- Graph node RIIE1-D2SHARP (review C-AQ): every V-containing row
in the complete retained-envelope table is bounded at cost 377/64. The
nonsaturated middle row uses its lower-W threshold. The repeated J3 rows
are the same expressions already included here. -/
theorem retained_transport_envelopes {n U W : ℝ} (hn : 4 ≤ n)
    (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 < W) (hW1 : W ≤ 1)
    (hWU : W ≤ U^((3-1/(2*n))/(2*n))) :
    let a := 1-1/(2*n)
    let h := a+2
    let B := W*U^(-(377/64 : ℝ))
    W^(n-1)*U^(-2*a-9/2) ≤ B ∧
    W^(n-2)*U^(-2*a-9/2) ≤ B ∧
    (U^(h/(2*n-1)) ≤ W → U^(a+3/2)*W^(-5*n+1) ≤ B) ∧
    U^(-a-3)*W^(n-1-n/h) ≤ B ∧
    U^(-2*a-9/2)*W^(2*n-2-n/h) ≤ B ∧
    U^(-2*a-9/2)*W^(4*n-2-3*n/h) ≤ B ∧
    W*U^(-(7/(2*a)-a-1/2)) ≤ B ∧
    U^(-a-7/2)*W^(n-1) ≤ B ∧
    U^(-2*a-9/2)*W^(3*n-2-2*n/h) ≤ B ∧
    W*U^(-(4/a-a)) ≤ B ∧
    U^(-a-7/2)*W^(n-2) ≤ B ∧
    U^(-2*a-9/2)*W^(n-2+2*n*(a*(a+1))/h) ≤ B ∧
    W*U^(-(5/a-2*a)) ≤ B ∧
    U^(-(2 : ℝ))*W^(n-1-n/h) ≤ B ∧
    U^(-a-7/2)*W^(2*n-2-n/h) ≤ B := by
  let a := 1-1/(2*n)
  let h := a+2
  let B := W*U^(-(377/64 : ℝ))
  have ha1 : a ≤ 1 := by
    dsimp [a]
    have hn0 : 0 < n := by linarith
    have hi : 0 ≤ 1/(2*n) := by positivity
    linarith
  have hhid : h = 3-1/(2*n) := by dsimp [h,a]; ring
  obtain ⟨hp1,hp2,hp3,hp4,hp5,hq1,hq2,hq4⟩ := retained_transport_exponents hn
  have hbase := retained_saturated_bound hn hU hU1 hW hWU
  have hstrong (p : ℝ) (hp : n-2 ≤ p) : U^(-2*a-9/2)*W^p ≤ B := by
    calc
      _ ≤ U^(-2*a-9/2)*W^(n-2) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hW hW1 hp) (by positivity)
      _ ≤ B := by rw [mul_comm]; exact hbase
  have hweak (p q : ℝ) (hp : 1 ≤ p) (hq : q ≤ (377/64 : ℝ)) : U^(-q)*W^p ≤ B := by
    have hwp : W^p ≤ W := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hW hW1 hp
    have huq : U^(-q) ≤ U^(-(377/64 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)
    exact (mul_le_mul huq hwp (by positivity) (by positivity)).trans_eq (mul_comm _ _)
  have hns (hh : U^(h/(2*n-1)) ≤ W) : U^(a+3/2)*W^(-5*n+1) ≤ B := by
    rw [hhid] at hh
    exact (retained_nonsaturated_bound hn hU hU1 hW hh).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by norm_num :
          -(377/64 : ℝ) ≤ -(327/56 : ℝ))) hW.le)
  refine ⟨?_,hbase,hns,?_,hstrong _ hp2,hstrong _ hp3,?_,?_,hstrong _ hp4,
    ?_,?_,hstrong _ hp5,?_,?_,?_⟩
  · rw [mul_comm]; exact hstrong (n-1) (by linarith)
  · convert hweak (n-1-n/h) (a+3) hp1.le (by linarith) using 1 <;> congr 2 <;> ring
  · rw [mul_comm]
    simpa only [Real.rpow_one] using hweak 1 (7/(2*a)-a-1/2) le_rfl (by linarith)
  · convert hweak (n-1) (a+7/2) (by linarith) (by linarith) using 1 <;> congr 2 <;> ring
  · rw [mul_comm]
    simpa only [Real.rpow_one] using hweak 1 (4/a-a) le_rfl (by linarith)
  · convert hweak (n-2) (a+7/2) (by linarith) (by linarith) using 1 <;> congr 2 <;> ring
  · rw [mul_comm]
    simpa only [Real.rpow_one] using hweak 1 (5/a-2*a) le_rfl (by linarith)
  · exact hweak _ 2 hp1.le (by norm_num)
  · convert hweak (2*n-2-n/h) (a+7/2) (by linarith) (by linarith) using 1 <;> congr 2 <;> ring

/-- Graph node RIIE1-D2SHARP (review C-AQ, final loss paragraph): one
positive eta threshold controls every coefficient in a finite retained table.
The choice is made before U, W, the cone and epsilon. -/
theorem retained_finite_loss_choice {N : ℕ} (loss : Fin N → ℝ) :
    ∃ eta0 > 0, ∀ eta : ℝ, 0 ≤ eta → eta ≤ eta0 →
      ∀ i : Fin N, loss i*eta < (23/128 : ℝ) := by
  let A := ∑ i : Fin N, |loss i|
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨23/(256*(A+1)),by positivity,?_⟩
  intro eta heta heta0 i
  have hi : loss i ≤ A := (le_abs_self _).trans
    (Finset.single_le_sum (fun j _ => abs_nonneg (loss j)) (Finset.mem_univ i))
  have hmul := mul_le_mul_of_nonneg_right hi heta
  have hbound := mul_le_mul_of_nonneg_left heta0 hA
  have hstrict : A*(23/(256*(A+1))) < (23/128 : ℝ) := by
    apply (mul_lt_mul_iff_right₀ (by positivity : 0 < 256*(A+1))).mp
    field_simp
    nlinarith
  exact hmul.trans_lt (hbound.trans_lt hstrict)

end CriticalCollapse.RiiEps
