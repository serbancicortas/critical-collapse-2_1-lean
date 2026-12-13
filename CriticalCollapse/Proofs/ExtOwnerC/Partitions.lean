module

public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set

/-- The source coefficient A_m in. OrderedFinpartition
lists set partitions canonically by increasing last element of each block. -/
noncomputable def fdbReciprocalCoefficient (C : ℝ) (m : ℕ) : ℝ :=
  ∑ c : OrderedFinpartition m, (c.length.factorial:ℝ)*4^(1+c.length)*C^c.length

/-- The source coefficient D_m in, with D_0=C. -/
noncomputable def fdbLapseCoefficient (C : ℝ) (m : ℕ) : ℝ :=
  C * ∑ c : OrderedFinpartition m, C^c.length

/-- Graph node P51E3-FDB: summing the
sizes of the disjoint blocks recovers the total derivative order. -/
theorem fdb_sum_partSize {m : ℕ} (c : OrderedFinpartition m) :
    ∑ i, c.partSize i = m := by
  simpa using c.sum_sigma_eq_sum (fun _ => (1:ℕ))

/-- Graph node P51E3-FDB: the product
of weighted block jets retains the total V-weight. -/
theorem fdb_partition_product {m : ℕ} (c : OrderedFinpartition m)
    {B t : ℝ} (X : ℕ → ℝ)
    (hX : ∀ j, 1 ≤ j → j ≤ m → |X j| ≤ B*t^j) :
    |∏ i, X (c.partSize i)| ≤ B^c.length*t^m := by
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ i, B*t^(c.partSize i) := Finset.prod_le_prod₀
      (fun _ _ => abs_nonneg _) (fun i _ => hX _ (c.partSize_pos i) (c.partSize_le i))
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Finset.prod_pow_eq_pow_sum, fdb_sum_partSize]

/-- Graph node P51E3-FDB: the exact
partition sum controls an exponential jet on a classical interval. -/
theorem fdb_exponential_partition {J : Set ℝ} {v : ℝ} {m : ℕ}
    {f : ℝ → ℝ} {C S t : ℝ} (hJ : UniqueDiffOn ℝ J) (hv : v ∈ J)
    (hf : ContDiffOn ℝ m f J) (hC : 0 ≤ C) (hS : 0 ≤ S)
    (h0 : Real.exp (f v) ≤ C*S)
    (hjets : ∀ j, 1 ≤ j → j ≤ m → |iteratedDerivWithin j f J v| ≤ C*t^j) :
    |iteratedDerivWithin m (fun y => Real.exp (f y)) J v| ≤
      fdbLapseCoefficient C m*S*t^m := by
  have he := iteratedDerivWithin_comp_eq_sum_orderedFinpartition
    (g := Real.exp) (t := univ) (Real.contDiff_exp.contDiffAt.contDiffWithinAt)
    (hf v hv) uniqueDiffOn_univ hJ hv (mapsTo_univ _ _) le_rfl
  change iteratedDerivWithin m (fun y => Real.exp (f y)) J v = _ at he
  rw [he]
  calc
    _ ≤ ∑ c : OrderedFinpartition m,
        |iteratedDerivWithin c.length Real.exp univ (f v) *
          ∏ i, iteratedDerivWithin (c.partSize i) f J v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : OrderedFinpartition m, (C*S)*(C^c.length*t^m) := by
      apply Finset.sum_le_sum
      intro c _
      rw [iteratedDerivWithin_univ,iteratedDeriv_eq_iterate,Real.iter_deriv_exp,abs_mul,
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul h0 (fdb_partition_product c _ hjets)
        (abs_nonneg _) (mul_nonneg hC hS)
    _ = _ := by
      simp only [fdbLapseCoefficient,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      ring

/-- Graph node P51E3-FDB: the derivative
of inversion at a radius above x/4 has its exact factorial coefficient. -/
theorem fdb_inverse_outer (l : ℕ) {r x : ℝ} (hx : 0 < x) (hr : x/4 ≤ r) :
    |iteratedDerivWithin l (fun y : ℝ => y⁻¹) (Ioi 0) r| ≤
      (l.factorial:ℝ)*(4/x)^(l+1) := by
  have hrp : 0 < r := lt_of_lt_of_le (by positivity) hr
  rw [iteratedDerivWithin_of_isOpen isOpen_Ioi hrp,iteratedDeriv_eq_iterate,iter_deriv_inv]
  have he : (-1-(l:ℤ)) = -((l+1:ℕ):ℤ) := by omega
  rw [he,zpow_neg,zpow_natCast]
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (Nat.cast_nonneg l.factorial : (0:ℝ) ≤ l.factorial),abs_inv,abs_of_pos hrp]
  rw [← inv_pow]
  have hi : r⁻¹ ≤ 4/x := by
    calc
      r⁻¹ ≤ (x/4)⁻¹ := inv_anti₀ (by positivity) hr
      _ = 4/x := by field_simp
  gcongr

/-- Graph node P51E3-FDB: Faà di Bruno
for inversion with precisely the source partition coefficient A_m. -/
theorem fdb_reciprocal_partition {J : Set ℝ} {v : ℝ} {m : ℕ}
    {f : ℝ → ℝ} {C x t : ℝ} (hJ : UniqueDiffOn ℝ J) (hv : v ∈ J)
    (hf : ContDiffOn ℝ m f J) (hpos : ∀ y ∈ J, 0 < f y)
    (hx : 0 < x) (hlo : x/4 ≤ f v)
    (hjets : ∀ j, 1 ≤ j → j ≤ m → |iteratedDerivWithin j f J v| ≤ (C*x)*t^j) :
    |iteratedDerivWithin m (fun y => (f y)⁻¹) J v| ≤
      (fdbReciprocalCoefficient C m/x)*t^m := by
  have he := iteratedDerivWithin_comp_eq_sum_orderedFinpartition
    (g := fun y : ℝ => y⁻¹) (t := Ioi 0)
    ((contDiffAt_inv ℝ (hpos v hv).ne').contDiffWithinAt)
    (hf v hv) isOpen_Ioi.uniqueDiffOn hJ hv hpos le_rfl
  change iteratedDerivWithin m (fun y => (f y)⁻¹) J v = _ at he
  rw [he]
  calc
    _ ≤ ∑ c : OrderedFinpartition m,
        |iteratedDerivWithin c.length (fun y : ℝ => y⁻¹) (Ioi 0) (f v) *
          ∏ i, iteratedDerivWithin (c.partSize i) f J v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : OrderedFinpartition m,
        ((c.length.factorial:ℝ)*4^(1+c.length)*C^c.length/x)*t^m := by
      apply Finset.sum_le_sum
      intro c _
      rw [abs_mul]
      calc
        _ ≤ ((c.length.factorial:ℝ)*(4/x)^(c.length+1))*((C*x)^c.length*t^m) :=
          mul_le_mul (fdb_inverse_outer c.length hx hlo)
            (fdb_partition_product c _ hjets) (abs_nonneg _) (by positivity)
        _ = _ := by
          rw [div_pow,mul_pow,pow_succ x,show 1+c.length = c.length+1 by omega]
          field_simp
    _ = _ := by
      simp only [fdbReciprocalCoefficient,Finset.sum_div,Finset.sum_mul]

end CriticalCollapse.ExtOwnerC
