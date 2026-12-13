module

public import CriticalCollapse.Proofs.BpChainB.RegionEnergy
public import CriticalCollapse.Proofs.BpChainB.ErrorBound

@[expose] public section
namespace CriticalCollapse.BpChainB

/-- BP-PERT-b#terms,: powers of the
source P3 inequality absorb any finite power of s, including at v=0. -/
theorem source_p3_power {v s t a d : ℝ} {k : ℕ}
    (hv : 0 ≤ v) (hv1 : v ≤ 1) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hd : 0 < d) (ha : d + k*t ≤ a) (hP3 : v^t*s ≤ 1) :
    v^a*s^k ≤ v^d := by
  have hp := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hv _) hs) hP3 k
  simp only [one_pow] at hp
  have hmul := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hv d)
  have hpow : v^a ≤ v^(d+k*t) :=
    Real.rpow_le_rpow_of_exponent_ge' hv hv1 (by positivity) ha
  calc
    v^a*s^k ≤ v^(d+k*t)*s^k := mul_le_mul_of_nonneg_right hpow (pow_nonneg hs _)
    _ = v^d*(v^t*s)^k := by
      rw [mul_pow, ← Real.rpow_natCast (v^t) k,
        ← Real.rpow_mul hv, Real.rpow_add' hv (by positivity : d + k*t ≠ 0)]
      ring_nf
    _ ≤ v^d := by simpa only [mul_one] using hmul

/-- BP-PERT-b#terms,: the four exact
power reductions in (4.3), under the source P3 constraint. -/
theorem termIII_source_powers {p : ℕ} (hp : 2 ≤ p) {v s : ℝ}
    (hv : 0 ≤ v) (hv1 : v ≤ 1) (hs : 0 ≤ s)
    (hP3 : v^(1/(10*p) : ℝ)*s ≤ 1) :
    v^(2*p+5 : ℝ)*s^3 ≤ v^(2*p+97/20 : ℝ) ∧
    v^(2*p+9/2 : ℝ)*s ≤ v^(2*p+89/20 : ℝ) ∧
    v^(2*p+3 : ℝ)*s^2 ≤ v^(2*p+29/10 : ℝ) ∧
    v^(2*p+5/2 : ℝ)*s^2 ≤ v^(2*p+12/5 : ℝ) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have ht : 0 ≤ (1/(10*p) : ℝ) := by positivity
  have htle : (1/(10*p) : ℝ) ≤ 1/20 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 10*p)).mpr
    linarith
  refine ⟨?_,?_,?_,?_⟩
  · exact source_p3_power hv hv1 hs ht (by positivity) (by push_cast; linarith only [htle]) hP3
  · simpa only [pow_one] using source_p3_power (k := 1) (a := (2*p+9/2 : ℝ))
      (d := (2*p+89/20 : ℝ)) hv hv1 hs ht (by positivity) (by norm_num only [Nat.cast_one,one_mul]; linarith only [htle]) hP3
  · exact source_p3_power hv hv1 hs ht (by positivity) (by push_cast; linarith only [htle]) hP3
  · exact source_p3_power hv hv1 hs ht (by positivity) (by push_cast; linarith only [htle]) hP3

/-- BP-PERT-b#terms (4.3),: collection
of the four actual incoming squared majorants after the energy estimate.
The numerical roundings are upwards and the four stated v powers are kept.
This is a coefficient helper, not a complete graph-node export. -/
theorem termIII_collect {p : ℕ} (hp : 2 ≤ p) {L U A lam v s T : ℝ}
    (hL : 0 ≤ L) (hU : 0 < U) (hA : 0 ≤ A)
    (hv : 0 ≤ v) (hv1 : v ≤ 1) (hs : 0 ≤ s)
    (hP3 : v^(1/(10*p) : ℝ)*s ≤ 1)
    (hT : T ≤ 640000*L^2*v*s*(
      32768000000*L*A^3/U*lam^2*v^(2*p+4)*s^2 +
      1280000*A^3*U*(max 1 U)^(1/10 : ℝ)*lam^2*v^(2*p+7/2 : ℝ) +
      1128960000*A^2*lam^2*v^(2*p+2)*s +
      2560000*A^2*(max 1 U)^(1/10 : ℝ)/L*lam^2*v^(2*p+3/2 : ℝ)*s)) :
    T ≤ (21000000000000000*L^3*A^3*U⁻¹*v^(67/20 : ℝ) +
      820000000000*L^2*A^3*U*(max 1 U)^(1/10 : ℝ)*v^(59/20 : ℝ) +
      730000000000000*L^2*A^2*v^(7/5 : ℝ) +
      1640000000000*L*A^2*(max 1 U)^(1/10 : ℝ)*v^(9/10 : ℝ))*
      (lam^2*v^(2*p+3/2 : ℝ)) := by
  obtain ⟨h1,h2,h3,h4⟩ := termIII_source_powers hp hv hv1 hs hP3
  have hpR : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hvadd (a b : ℝ) (ha : 0 < a+b) : v^a*v^b = v^(a+b) :=
    (Real.rpow_add' hv ha.ne').symm
  have hnat (n : ℕ) : v^n = v^(n : ℝ) := (Real.rpow_natCast v n).symm
  have he1 : v*v^(2*p+4)*s*s^2 = v^(2*p+5 : ℝ)*s^3 := by
    rw [hnat]
    nth_rw 1 [← Real.rpow_one v]
    rw [hvadd 1 _ (by positivity)]
    push_cast
    convert rfl using 1 <;> ring
  have he2 : v*v^(2*p+7/2 : ℝ)*s = v^(2*p+9/2 : ℝ)*s := by
    nth_rw 1 [← Real.rpow_one v]
    rw [hvadd 1 _ (by positivity)]
    congr 2
    ring
  have he3 : v*v^(2*p+2)*s*s = v^(2*p+3 : ℝ)*s^2 := by
    rw [hnat]
    nth_rw 1 [← Real.rpow_one v]
    rw [hvadd 1 _ (by positivity)]
    push_cast
    convert rfl using 1 <;> ring
  have he4 : v*v^(2*p+3/2 : ℝ)*s*s = v^(2*p+5/2 : ℝ)*s^2 := by
    nth_rw 1 [← Real.rpow_one v]
    rw [hvadd 1 _ (by positivity)]
    convert rfl using 1 <;> ring
  have heF (a e : ℝ) (ha : 0 < a) (he : e = a+(2*p+3/2 : ℝ)) :
      v^e = v^a*v^(2*p+3/2 : ℝ) := by
    rw [hvadd a _ (by positivity),he]
  have hround1 : (20971520000000000 : ℝ) ≤ 21000000000000000 := by norm_num
  have hround2 : (819200000000 : ℝ) ≤ 820000000000 := by norm_num
  have hround3 : (722534400000000 : ℝ) ≤ 730000000000000 := by norm_num
  have hround4 : (1638400000000 : ℝ) ≤ 1640000000000 := by norm_num
  have hcL : L^2/L ≤ L := by
    by_cases h : L=0
    · simp [h]
    · exact le_of_eq (by field_simp)
  have h4' := mul_le_mul_of_nonneg_left h4
    (show 0 ≤ 1640000000000*L*A^2*(max 1 U)^(1/10 : ℝ)*lam^2 by positivity)
  have h1' := mul_le_mul_of_nonneg_left h1
    (show 0 ≤ 21000000000000000*L^3*A^3/U*lam^2 by positivity)
  have h2' := mul_le_mul_of_nonneg_left h2
    (show 0 ≤ 820000000000*L^2*A^3*U*(max 1 U)^(1/10 : ℝ)*lam^2 by positivity)
  have h3' := mul_le_mul_of_nonneg_left h3
    (show 0 ≤ 730000000000000*L^2*A^2*lam^2 by positivity)
  calc
    T ≤ _ := hT
    _ = 20971520000000000*L^3*A^3/U*lam^2*(v*v^(2*p+4)*s*s^2) +
      819200000000*L^2*A^3*U*(max 1 U)^(1/10 : ℝ)*lam^2*(v*v^(2*p+7/2 : ℝ)*s) +
      722534400000000*L^2*A^2*lam^2*(v*v^(2*p+2)*s*s) +
      1638400000000*(L^2/L)*A^2*(max 1 U)^(1/10 : ℝ)*lam^2*(v*v^(2*p+3/2 : ℝ)*s*s) := by ring
    _ ≤ 21000000000000000*L^3*A^3/U*lam^2*(v^(2*p+5 : ℝ)*s^3) +
      820000000000*L^2*A^3*U*(max 1 U)^(1/10 : ℝ)*lam^2*(v^(2*p+9/2 : ℝ)*s) +
      730000000000000*L^2*A^2*lam^2*(v^(2*p+3 : ℝ)*s^2) +
      1640000000000*L*A^2*(max 1 U)^(1/10 : ℝ)*lam^2*(v^(2*p+5/2 : ℝ)*s^2) := by
      rw [he1,he2,he3,he4]
      gcongr
    _ ≤ 21000000000000000*L^3*A^3/U*lam^2*v^(2*p+97/20 : ℝ) +
      820000000000*L^2*A^3*U*(max 1 U)^(1/10 : ℝ)*lam^2*v^(2*p+89/20 : ℝ) +
      730000000000000*L^2*A^2*lam^2*v^(2*p+29/10 : ℝ) +
      1640000000000*L*A^2*(max 1 U)^(1/10 : ℝ)*lam^2*v^(2*p+12/5 : ℝ) := by
      linarith only [h1',h2',h3',h4']
    _ = _ := by
      rw [heF (67/20) (2*p+97/20) (by norm_num) (by ring),
        heF (59/20) (2*p+89/20) (by norm_num) (by ring),
        heF (7/5) (2*p+29/10) (by norm_num) (by ring),
        heF (9/10) (2*p+12/5) (by norm_num) (by ring)]
      ring

end CriticalCollapse.BpChainB
