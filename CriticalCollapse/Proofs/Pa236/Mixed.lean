module

public import CriticalCollapse.Proofs.Pa236.Product

@[expose] public section
namespace CriticalCollapse.Pa236
open Set

/-- Graph node P52G-PA (P52-GAPS L72–75): integration of the commuted
radius wave equation gives the P4 increment. The input bounds are the
previously derived P1–P3 scales, and all derivatives are within the rectangle. -/
theorem p52gPa_mixed_increment {k : ℕ} {Λ T u x w A B : ℝ}
    {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hT : 0 < T)
    (hs : IsDoubleNullSolution k Λ D Ω2 r φ)
    (hcl : D ⊆ closure (interior D))
    (htrace : ∀ v ∈ Icc 0 T, (u,v) ∈ D) (hx : 0 < x)
    (hΩ : ∀ j ≤ k-1, ∀ v ∈ Icc 0 T,
      |((partialV D)^[j] Ω2) (u,v)| ≤
        A*x^(w-1)*(x^w)^j)
    (hr : ∀ j ≤ k-1, ∀ v ∈ Icc 0 T,
      |((partialV D)^[j] r) (u,v)| ≤
        B*x*(x^w)^j)
    {i : ℕ} (hi : i ≤ k-1) {V : ℝ} (hV : V ∈ Icc 0 T) :
    |partialU D
        ((partialV D)^[i] r) (u,V) -
      partialU D
        ((partialV D)^[i] r) (u,0)| ≤
      (|Λ|/2 * (2:ℝ)^i * A * B) * V * x^(((i : ℝ)+1)*w) := by
  have hk := hs.1
  have hD := hs.2.1
  have hrreg := hs.2.2.2.1
  have huReg : ContDiffOn ℝ k (partialU D r) D := Calc.contDiffOn_partialU hD hrreg
  have hg : ContDiffOn ℝ 1 ((partialV D)^[i] (partialU D r)) D :=
    Calc.contDiffOn_iterate_partialV hD i 1 (huReg.of_le (by norm_cast; omega))
  have hcomm := Calc.iterate_partialV_partialU_comm hD hcl i
    (hrreg.of_le (by norm_cast; omega))
  have hbase : EqOn (partialV D (partialU D r))
      (fun p => (Λ/2)*(Ω2 p*r p)) D := by
    intro p hp
    rw [Calc.partialV_partialU_comm hD hcl (hrreg.of_le (by norm_cast; omega)) hp]
    have he := (hs.2.2.2.2.2.2 p hp).2.1
    linarith
  have hslice : ContDiffOn ℝ 1
      (fun v => ((partialV D)^[i] (partialU D r)) (u,v)) (Icc 0 T) :=
    hg.comp (contDiffOn_const.prodMk contDiffOn_id) htrace
  have hdb : ∀ v ∈ Icc 0 T,
      ‖derivWithin (fun z => ((partialV D)^[i] (partialU D r)) (u,z))
        (Icc 0 T) v‖ ≤ (|Λ|/2 * (2:ℝ)^i * A * B) * x^(((i : ℝ)+1)*w) := by
    intro v hv
    have hd := (hg.differentiableOn one_ne_zero (u,v) (htrace v hv)).hasFDerivWithinAt.comp_hasDerivWithinAt
      v ((hasDerivWithinAt_const v (Icc 0 T) u).prodMk
        (hasDerivWithinAt_id v (Icc 0 T))) htrace
    simp only [Function.comp_def] at hd
    rw [hd.derivWithin (uniqueDiffOn_Icc hT v hv), Real.norm_eq_abs]
    change |partialV D ((partialV D)^[i] (partialU D r)) (u,v)| ≤ _
    rw [← Function.iterate_succ_apply' (partialV D) i (partialU D r),
      Function.iterate_succ_apply,
      Calc.iterate_partialV_congr i hbase (htrace v hv)]
    have hH : ContDiffOn ℝ i (fun p => (Λ/2)*(Ω2 p*r p)) D :=
      contDiffOn_const.mul ((hs.2.2.1.of_le (by norm_cast; omega)).mul
        (hrreg.of_le (by norm_cast; omega)))
    have he := Bt233.iterate_partialV_trace (uniqueDiffOn_Icc hT) hD htrace i hH
    rw [he v hv, iteratedDerivWithin_const_mul_field, abs_mul, abs_div,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hΩslice : ContDiffOn ℝ i (fun t => Ω2 (u,t)) (Icc 0 T) :=
      (hs.2.2.1.of_le (by norm_cast; omega)).comp
        (contDiffOn_const.prodMk contDiffOn_id) htrace
    have hrslice : ContDiffOn ℝ i (fun t => r (u,t)) (Icc 0 T) :=
      (hrreg.of_le (by norm_cast; omega)).comp
        (contDiffOn_const.prodMk contDiffOn_id) htrace
    have hΩb : ∀ j ≤ i, |iteratedDerivWithin j (fun t => Ω2 (u,t)) (Icc 0 T) v| ≤
        A*x^(w-1)*(x^w)^j := by
      intro j hj
      rw [← Bt233.iterate_partialV_trace (uniqueDiffOn_Icc hT) hD htrace j
        (hs.2.2.1.of_le (by norm_cast; omega)) v hv]
      exact hΩ j (hj.trans hi) v hv
    have hrb : ∀ j ≤ i, |iteratedDerivWithin j (fun t => r (u,t)) (Icc 0 T) v| ≤
        B*x*(x^w)^j := by
      intro j hj
      rw [← Bt233.iterate_partialV_trace (uniqueDiffOn_Icc hT) hD htrace j
        (hrreg.of_le (by norm_cast; omega)) v hv]
      exact hr j (hj.trans hi) v hv
    have hp := p52gPa_product_bound (uniqueDiffOn_Icc hT) hv hΩslice hrslice
      (Real.rpow_pos_of_pos hx w).le hΩb hrb
    have hsum : (∑ j ∈ Finset.range (i+1), (i.choose j : ℝ)) = (2:ℝ)^i := by
      exact_mod_cast Nat.sum_range_choose i
    rw [hsum] at hp
    have hwgt : x^(w-1)*x*(x^w)^i = x^(((i : ℝ)+1)*w) := by
      calc
        x^(w-1)*x*(x^w)^i = x^(w-1)*x^(1:ℝ)*x^(w*(i:ℝ)) := by
          rw [Real.rpow_one,Real.rpow_mul_natCast hx.le]
        _ = x^((w-1+1)+w*(i:ℝ)) := by
          rw [← Real.rpow_add hx,← Real.rpow_add hx]
        _ = _ := by congr 1; ring
    calc
      |Λ|/2 * |iteratedDerivWithin i ((fun t => Ω2 (u,t)) * (fun t => r (u,t))) (Icc 0 T) v| ≤
          |Λ|/2 * ((2:ℝ)^i*A*B*x^(w-1)*x*(x^w)^i) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by rw [show (2:ℝ)^i*A*B*x^(w-1)*x*(x^w)^i =
          (2:ℝ)^i*A*B*(x^(w-1)*x*(x^w)^i) by ring,hwgt]; ring
  have hm := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_derivWithin_le
    (hslice.differentiableOn one_ne_zero) hdb ⟨le_rfl,hT.le⟩ hV
  rw [hcomm (htrace V hV),hcomm (htrace 0 ⟨le_rfl,hT.le⟩)] at hm
  simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg hV.1,
    mul_assoc,mul_comm,mul_left_comm] using hm

end CriticalCollapse.Pa236
