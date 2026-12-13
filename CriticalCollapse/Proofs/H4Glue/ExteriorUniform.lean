module

public import CriticalCollapse.Proofs.H4Glue.ExteriorConstant

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set MeasureTheory B0.Hyp51

/-- Graph node H4-EXT (H4-CHECK L227–246; BRANCH-ZERO L146–158):
the full exterior conclusion with the explicit uniform coefficient
1+CY+8(max(2C^8,CY))^3, CY=100C^12/(4w+1/2), from the full B0-IN51
source output. This coefficient depends only on the source C(n,|Lambda|)
and w(n), and is independent of the background instance and both cutoffs.
Only the derived H2/H3/H4(j<=2)/H5/H8/H9 rows are used. Positive
radius and its lower bound follow from H5 and the background smallness;
the mixed-row conversions follow from frozen Schwarz identities.
No separately assumed fourth scalar or transport estimate is used. -/
theorem h4Ext_explicit_constant_from_background_of_inputs {Q : Rectangle} {Λ uin b w C κ : ℝ} {n : ℕ}
    {Ω r φ Ωminus rminus φminus : ℝ × ℝ → ℝ}
    (hn : 4 ≤ n) (hw : w = (2*(n:ℝ)-1)/(2*(n:ℝ))+1)
    (huin : uin < 0) (hb : 0 < b) (hI : Q.I = Ico uin 0) (hJ : Q.J = Icc 0 b)
    (hC : 2 ≤ C) (hsmall : C*|uin|^w ≤ 1/4)
    (hB0IN51 :
      IsDoubleNullSolution 3 Λ Q.domain Ω r φ ∧
      EqOn Ω Ωminus {p | p.1 ∈ Ico uin 0 ∧ p.2 = 0} ∧
      EqOn r rminus {p | p.1 ∈ Ico uin 0 ∧ p.2 = 0} ∧
      EqOn φ φminus {p | p.1 ∈ Ico uin 0 ∧ p.2 = 0} ∧
      ∀ p ∈ Q.domain,
        C⁻¹*|Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C*|Real.log (-p.1)| ∧
        C⁻¹*|p.1|⁻¹ ≤ |partialU Q.domain φ p| ∧
        |partialU Q.domain φ p| ≤ C*|p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 → |v Q j φ p| ≤ C*|p.1|^((j:ℝ)*w)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |v Q (j-1) (partialU Q.domain (partialV Q.domain φ)) p| ≤ C*|p.1|^((j:ℝ)*w-1)) ∧
        |r p+p.1/2| ≤ C*|p.1|^(w+1) ∧
        |partialU Q.domain r p+1/2| ≤ C*|p.1|^w ∧
        |partialV Q.domain r p-κ/2*|p.1|^(w+1)| ≤ C*|p.1|^(w+1)*|p.1|^(2-(w-1)*w) ∧
        (∀ i : ℕ, i ≤ 4 → |v Q i r p| ≤ C*|p.1|^((i:ℝ)*w+1)) ∧
        |partialU Q.domain r p| ≤ C ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |v Q (i-1) (partialU Q.domain (partialV Q.domain r)) p| ≤ C*|p.1|^((i:ℝ)*w)) ∧
        C⁻¹*|p.1|^(w-1) ≤ Ω p ∧ Ω p ≤ C*|p.1|^(w-1) ∧
        |partialU Q.domain Ω p| ≤ C*|p.1|^(w-2) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |v Q j (fun q => Real.log (Ω q)) p| ≤ C*|p.1|^((j:ℝ)*w)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |v Q (j-1) (partialU Q.domain (partialV Q.domain (fun q => Real.log (Ω q)))) p| ≤
            C*|p.1|^((j:ℝ)*w-1)))
    : let K := 1+(100*C^12)/(4*w-1/2+1)+8*(max (2*C^8) ((100*C^12)/(4*w-1/2+1)))^3
      0 < K ∧
      ContinuousOn (fun p : ℝ × ℝ => ∫ t in p.1..0, v Q 3
        (fun q => partialV Q.domain r q*partialU Q.domain φ q/(2*Real.sqrt (r q))) (t,p.2)) Q.domain ∧
      ∀ u ∈ Ico uin 0,
        ContDiffOn ℝ 4 (fun V => φ (u,V)) (Icc 0 b) ∧
        ContinuousOn (iteratedDerivWithin 4 (fun V => φ (u,V)) (Icc 0 b)) (Icc 0 b) ∧
        ∀ V ∈ Icc 0 b,
          (iteratedDerivWithin 3
            (fun v => Real.sqrt (r (u,v))*derivWithin (fun t => φ (u,t)) (Icc 0 b) v) (Icc 0 b) V =
              ∫ t in u..0, v Q 3
                (fun q => partialV Q.domain r q*partialU Q.domain φ q/(2*Real.sqrt (r q))) (t,V)) ∧
          |iteratedDerivWithin 3
            (fun v => Real.sqrt (r (u,v))*derivWithin (fun t => φ (u,t)) (Icc 0 b) v) (Icc 0 b) V| ≤
              K*|u|^(4*w+1/2) ∧
          |iteratedDerivWithin 4 (fun v => φ (u,v)) (Icc 0 b) V| ≤ K*|u|^(4*w) := by
  have hsol := hB0IN51.1
  have hrows := hB0IN51.2.2.2.2
  have hnreal : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hw0 : 0 ≤ w := by
    rw [hw]
    have : 0 ≤ (2*(n:ℝ)-1)/(2*(n:ℝ)) := div_nonneg (by linarith) (by positivity)
    linarith only [this]
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have hrad : ∀ p ∈ Q.domain, |p.1|/4 ≤ r p := by
    intro p hp
    have hpI : p.1 ∈ Ico uin 0 := hI ▸ hp.1
    have hU : 0 < |p.1| := abs_pos.mpr hpI.2.ne
    have hUin : |p.1| ≤ |uin| := by
      rw [abs_of_neg hpI.2,abs_of_neg huin]
      linarith only [hpI.1]
    have hsize : C*|p.1|^w ≤ 1/4 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hUin hw0) hC0).trans hsmall
    have hrow := (hrows p hp).2.2.2.2.2.2.1
    rw [Real.rpow_add hU,Real.rpow_one] at hrow
    have hneg : p.1 = -|p.1| := by rw [abs_of_neg hpI.2,neg_neg]
    have hh := (abs_le.mp hrow).1
    nlinarith only [hh,hneg,mul_le_mul_of_nonneg_right hsize hU.le]
  have hr : ∀ p ∈ Q.domain, 0 < r p := by
    intro p hp
    have hpI : p.1 ∈ Ico uin 0 := hI ▸ hp.1
    exact (div_pos (abs_pos.mpr hpI.2.ne) (by norm_num : (0:ℝ) < 4)).trans_le (hrad p hp)
  have hmφ : EqOn (partialV Q.domain (partialU Q.domain φ))
      (partialU Q.domain (partialV Q.domain φ)) Q.domain :=
    fun p hp => Calc.partialV_partialU_comm Q.unique Q.interiorDense
      (hsol.2.2.2.2.1.of_le (by norm_num)) hp
  have hmr : EqOn (partialV Q.domain (partialU Q.domain r))
      (partialU Q.domain (partialV Q.domain r)) Q.domain :=
    fun p hp => Calc.partialV_partialU_comm Q.unique Q.interiorDense
      (hsol.2.2.2.1.of_le (by norm_num)) hp
  apply h4Ext_explicit_constant_of_rows hn hw huin hb hI hJ hC hsol hr hrad
  · intro p hp
    have h := (hrows p hp).2.2.2.2.2.2.2.2.2.1 0 (by omega)
    simpa only [v,Function.iterate_zero,id_eq, Nat.cast_zero,zero_mul,zero_add,Real.rpow_one] using (le_trans (le_abs_self _) h)
  · intro p hp
    have h := (hrows p hp).2.2.2.2.2.2.2.2.2.1 1 (by omega)
    simpa only [Nat.cast_ofNat, Nat.cast_one,one_mul] using h
  · intro p hp
    have h := (hrows p hp).2.2.2.2.2.2.2.2.2.1 2 (by omega)
    simpa only [Nat.cast_ofNat, Nat.cast_one,one_mul] using h
  · intro p hp
    have h := (hrows p hp).2.2.2.2.2.2.2.2.2.1 3 (by omega)
    simpa only [Nat.cast_ofNat, Nat.cast_one,one_mul] using h
  · intro p hp
    have h := (hrows p hp).2.2.2.2.2.2.2.2.2.1 4 (by omega)
    simpa only [Nat.cast_ofNat, Nat.cast_one,one_mul] using h
  · intro p hp
    simpa only [Real.rpow_neg_one] using (hrows p hp).2.2.2.1
  · intro p hp
    have h := (hrows p hp).2.2.2.2.2.1 1 (by omega) (by omega)
    have he := Calc.iterate_partialV_congr 0 hmφ hp
    change v Q 1 (partialU Q.domain φ) p = v Q 0 (partialU Q.domain (partialV Q.domain φ)) p at he
    rw [he]
    simpa only [Nat.cast_ofNat, Nat.cast_one,one_mul] using h
  · intro p hp
    have h := (hrows p hp).2.2.2.2.2.1 2 (by omega) (by omega)
    have he := Calc.iterate_partialV_congr 1 hmφ hp
    change v Q 2 (partialU Q.domain φ) p = v Q 1 (partialU Q.domain (partialV Q.domain φ)) p at he
    rw [he]
    simpa only [Nat.cast_ofNat, Nat.cast_one,one_mul] using h
  · intro p hp
    have h := (hrows p hp).2.2.2.2.1 1 (by omega) (by omega)
    simpa only [Nat.cast_ofNat, Nat.cast_one,one_mul] using h
  · intro p hp
    have h := (hrows p hp).2.2.2.2.1 2 (by omega) (by omega)
    simpa only [Nat.cast_ofNat, Nat.cast_one,one_mul] using h
  · intro p hp
    have h := (hrows p hp).2.2.2.2.1 3 (by omega) (by omega)
    simpa only [Nat.cast_ofNat, Nat.cast_one,one_mul] using h
  · intro p hp
    simpa only [Real.rpow_zero,mul_one] using (hrows p hp).2.2.2.2.2.2.2.2.2.2.1
  · intro p hp
    have h := (hrows p hp).2.2.2.2.2.2.2.2.2.2.2.1 1 (by omega) (by omega)
    have he := Calc.iterate_partialV_congr 0 hmr hp
    change v Q 1 (partialU Q.domain r) p = v Q 0 (partialU Q.domain (partialV Q.domain r)) p at he
    rw [he]
    simpa only [Nat.cast_ofNat, Nat.cast_one,one_mul] using h
  · intro p hp
    have h := (hrows p hp).2.2.2.2.2.2.2.2.2.2.2.1 2 (by omega) (by omega)
    have he := Calc.iterate_partialV_congr 1 hmr hp
    change v Q 2 (partialU Q.domain r) p = v Q 1 (partialU Q.domain (partialV Q.domain r)) p at he
    rw [he]
    simpa only [Nat.cast_ofNat, Nat.cast_one,one_mul] using h

end CriticalCollapse.H4Glue
