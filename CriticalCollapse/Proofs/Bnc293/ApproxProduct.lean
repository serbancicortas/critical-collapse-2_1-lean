module

public import CriticalCollapse.Proofs.Bnc293.ApproxSmallJets

@[expose] public section

namespace CriticalCollapse.Bnc293

open Set Finset Filter Topology

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
the C^k norm of the cutoff error is controlled by the small Taylor constant,
uniformly in the cutoff scale. In particular no (k+1)-st datum derivative is used. -/
theorem bnc09RpLoc_cutoff_product_bound {H ρ K e : ℝ} (hH : 0 < H)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (_hρH : 2*ρ ≤ H) (hK : 0 ≤ K) (he : 0 ≤ e)
    {k : ℕ} {χ f : ℝ → ℝ} (hχ : ContDiff ℝ k χ)
    (htail : ∀ x ≥ (2 : ℝ), χ x = 0)
    (hχK : ∀ j ≤ k, ∀ x ∈ Icc (0 : ℝ) 2, |iteratedDeriv j χ x| ≤ K)
    (hf : ContDiffOn ℝ k f (Icc 0 H))
    (hsmall : ∀ x ∈ Icc (0 : ℝ) (2*ρ), ∀ j ≤ k,
      |iteratedDerivWithin j f (Icc 0 H) x| ≤ e*x^(k-j)) :
    YClass.ckNorm k H (fun x => χ (x/ρ)*f x) ≤ K*e*(4 : ℝ)^k := by
  have cχ : ContDiffOn ℝ k (fun x => χ (x/ρ)) (Icc 0 H) :=
    hχ.comp_contDiffOn (contDiffOn_id.div_const ρ)
  apply YClass.ckNorm_le (by positivity)
  intro j hj x hx
  have hprod := iteratedDerivWithin_mul hx (uniqueDiffOn_Icc hH)
    ((cχ.of_le (by exact_mod_cast hj)) x hx) ((hf.of_le (by exact_mod_cast hj)) x hx)
  change iteratedDerivWithin j (fun x => χ (x/ρ)*f x) (Icc 0 H) x = _ at hprod
  rw [hprod]
  by_cases hx2 : x ≤ 2*ρ
  · have hterm : ∀ i ∈ range (j+1),
        |(j.choose i : ℝ) * iteratedDerivWithin i (fun y => χ (y/ρ)) (Icc 0 H) x *
          iteratedDerivWithin (j-i) f (Icc 0 H) x| ≤
        (j.choose i : ℝ)*(K*e)*(2 : ℝ)^k := by
      intro i hi
      have hij : i ≤ j := by have := mem_range.mp hi; omega
      have hz : x/ρ ∈ Icc (0 : ℝ) 2 :=
        ⟨div_nonneg hx.1 hρ.le,(div_le_iff₀ hρ).2 hx2⟩
      have hc : |iteratedDerivWithin i (fun y => χ (y/ρ)) (Icc 0 H) x| ≤ (1/ρ)^i*K := by
        rw [bnc09RpLoc_scaled_cutoff_jet hH hχ (hij.trans hj) hx,abs_mul,
          abs_pow,abs_of_pos (one_div_pos.mpr hρ)]
        exact mul_le_mul_of_nonneg_left (hχK i (hij.trans hj) _ hz) (by positivity)
      have hff : |iteratedDerivWithin (j-i) f (Icc 0 H) x| ≤ e*(2*ρ)^(k-(j-i)) :=
        (hsmall x ⟨hx.1,hx2⟩ (j-i) (by omega)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx2 _) he)
      calc
        |(j.choose i : ℝ) * iteratedDerivWithin i (fun y => χ (y/ρ)) (Icc 0 H) x *
            iteratedDerivWithin (j-i) f (Icc 0 H) x| =
          (j.choose i : ℝ) * |iteratedDerivWithin i (fun y => χ (y/ρ)) (Icc 0 H) x| *
            |iteratedDerivWithin (j-i) f (Icc 0 H) x| := by
              rw [abs_mul,abs_mul,Nat.abs_cast]
        _ ≤ (j.choose i : ℝ)*((1/ρ)^i*K)*(e*(2*ρ)^(k-(j-i))) := by
          gcongr
        _ = ((j.choose i : ℝ)*(K*e))*((1/ρ)^i*(2*ρ)^(k-(j-i))) := by ring
        _ ≤ ((j.choose i : ℝ)*(K*e))*(2 : ℝ)^k :=
          mul_le_mul_of_nonneg_left (bnc09RpLoc_scale_cancellation hρ hρ1 hj hij) (by positivity)
    have hsum : (∑ i ∈ range (j+1), (j.choose i : ℝ)) = (2 : ℝ)^j := by
      exact_mod_cast Nat.sum_range_choose j
    calc
      |∑ i ∈ range (j+1), (j.choose i : ℝ) *
          iteratedDerivWithin i (fun y => χ (y/ρ)) (Icc 0 H) x *
          iteratedDerivWithin (j-i) f (Icc 0 H) x| ≤
        ∑ i ∈ range (j+1), |(j.choose i : ℝ) *
          iteratedDerivWithin i (fun y => χ (y/ρ)) (Icc 0 H) x *
          iteratedDerivWithin (j-i) f (Icc 0 H) x| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range (j+1), (j.choose i : ℝ)*(K*e)*(2 : ℝ)^k := sum_le_sum hterm
      _ = (2 : ℝ)^j*(K*e)*(2 : ℝ)^k := by rw [← sum_mul,← sum_mul,hsum]
      _ ≤ (2 : ℝ)^k*(K*e)*(2 : ℝ)^k := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj) (mul_nonneg hK he))
          (by positivity)
      _ = K*e*(4 : ℝ)^k := by
        have h4 : (4 : ℝ)^k = (2 : ℝ)^k*(2 : ℝ)^k := by rw [← mul_pow]; norm_num
        rw [h4]
        ring
  · have hzero : ∀ i ∈ range (j+1),
        (j.choose i : ℝ) * iteratedDerivWithin i (fun y => χ (y/ρ)) (Icc 0 H) x *
          iteratedDerivWithin (j-i) f (Icc 0 H) x = 0 := by
      intro i hi
      have hij : i ≤ j := by have := mem_range.mp hi; omega
      rw [bnc09RpLoc_scaled_cutoff_jet hH hχ (hij.trans hj) hx,
        bnc09RpLoc_cutoff_tail_jet hχ (hij.trans hj) htail
          ((le_div_iff₀ hρ).2 (le_of_lt (lt_of_not_ge hx2)))]
      ring
    rw [sum_eq_zero hzero,abs_zero]
    positivity

end CriticalCollapse.Bnc293
