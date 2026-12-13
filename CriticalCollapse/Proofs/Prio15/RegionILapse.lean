module

public import CriticalCollapse.Proofs.Prio15.PowerChart
public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.B0in286.B0In31
public import CriticalCollapse.Proofs.Riabc272.Comparisons

@[expose] public section

namespace CriticalCollapse.Prio15
open Set B0 B0x287 Elem Riabc272 Ri211

/-- Analytic helper for Graph node GT-35:
the exact V-Jacobian cancels the singular paper lapse weight at the branch
zero exponent. This identity includes arbitrary negative source coordinates. -/
theorem gt35_lapseWeight_cancel {n : ℕ} (hn : 4 ≤ n) {u v : ℝ}
    (hv : v < 0) :
    (2 * (n : ℝ) * |b0VGamma n v| ^ (2 * (n : ℝ) - 1)) *
      (|u| / |v|) ^ (b0c n ^ 2) = 2 * (n : ℝ) * |u| ^ (b0c n ^ 2) := by
  have hvp : 0 < |v| := abs_pos.mpr hv.ne
  have hnR : (0 : ℝ) < 2 * (n : ℝ) := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have he : (1 / (2 * (n : ℝ))) * (2 * (n : ℝ) - 1) = b0c n ^ 2 := by
    rw [b0c_sq_eq n hn]
    ring
  have hJ : |b0VGamma n v| ^ (2 * (n : ℝ) - 1) = |v| ^ (b0c n ^ 2) := by
    unfold b0VGamma b0Vchart
    rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg v) _),
      ← Real.rpow_mul (abs_nonneg v), he]
  rw [hJ, Real.div_rpow (abs_nonneg u) (abs_nonneg v)]
  have hpow : |v| ^ (b0c n ^ 2) ≠ 0 := (Real.rpow_pos_of_pos hvp _).ne'
  field_simp

/-- Analytic helper for Graph node GT-35 (arXiv v1 L.1118–1126): the actual centre-data solution in Region I has a
uniform mixed-chart lapse bound. The coefficient is fixed by n alone;
no quantitative bound is an assumption. -/
theorem gt35_regionILapse_bound {n : ℕ} (hn : 4 ≤ n) {Λ a : ℝ}
    (hΛ : Λ < 0) (ha : a < 0)
    (hcut : |a| ≤ bootstrapThreshold Λ (b0c n ^ 2) (b0K n Λ))
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ (B0.regionI n Λ a)
      (paperLapse n Ω) (fun p => r (toUV n p)) (fun p => φ (toUV n p)))
    (hdata : HasCenterData (B0.regionI n Λ a) (phiCenterLog (b0c n))
      (paperLapse n Ω) (fun p => r (toUV n p)) (fun p => φ (toUV n p))) :
    ∀ p ∈ toUV n '' B0.regionI n Λ a,
      Ω p ≤ (3 * (n : ℝ) * Real.exp (1/2)) * |p.1| ^ (b0c n ^ 2) := by
  have hc := (b0Par_c_sq_mem n hn).2 (b0Par_c_sq_mem n hn).1
  have hK : 0 < b0K n Λ := by
    unfold b0K
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hreg : B0.regionI n Λ a = regionK (b0c n ^ 2) (b0K n Λ) a := by
    rw [B0in286.b0RegionI_eq_regionI hn, Ria279.regionI_eq_regionK (by linarith [hc.1])]
    rfl
  rw [hreg] at hsol hdata
  have hpos : ∀ p ∈ regionK (b0c n ^ 2) (b0K n Λ) a, p.1 < p.2 →
      0 < r (toUV n p) := by
    intro p hp hlt
    exact lt_of_le_of_ne (hdata.1 p hp).1
      (fun he => hlt.ne ((hdata.1 p hp).2.mp he.symm))
  have hcentre : ∀ t, (t,t) ∈ regionK (b0c n ^ 2) (b0K n Λ) a →
      r (toUV n (t,t)) = 0 ∧
      partialV (regionK (b0c n ^ 2) (b0K n Λ) a) (fun p => r (toUV n p)) (t,t) = 1/2 ∧
      paperLapse n Ω (t,t) = 1 ∧ φ (toUV n (t,t)) = phiCenterLog (b0c n) t := by
    intro t ht
    have hh := hdata.2 (t,t) ht rfl
    exact ⟨(hdata.1 (t,t) ht).2.mpr rfl, hh.1, hh.2.2.2.2.1, hh.2.1⟩
  have H := riaBc_global_comparisons hΛ hc.1 hc.2 hK ha hcut hsol hpos hcentre
  rintro p ⟨q,hq,rfl⟩
  have hqK : q ∈ regionK (b0c n ^ 2) (b0K n Λ) a := hreg ▸ hq
  have hv : q.2 < 0 := hqK.2.2.2.trans_lt (neg_neg_of_pos
    (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hqK.2.1.ne) _)))
  have hJ : 0 < 2 * (n : ℝ) * |b0VGamma n q.2| ^ (2 * (n : ℝ) - 1) := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    exact mul_pos (by linarith) (Real.rpow_pos_of_pos (abs_pos.mpr (b0Vchart_neg hv).ne) _)
  have hbound := mul_le_mul_of_nonneg_left (H q hqK).2.2.2.2.1 hJ.le
  have hΩ : (2 * (n : ℝ) * |b0VGamma n q.2| ^ (2 * (n : ℝ) - 1)) *
      paperLapse n Ω q = Ω (toUV n q) := by
    unfold paperLapse
    exact mul_div_cancel₀ _ hJ.ne'
  rw [hΩ] at hbound
  calc
    Ω (toUV n q) ≤ _ := hbound
    _ = ((3/2) * Real.exp (1/2)) *
        ((2 * (n : ℝ) * |b0VGamma n q.2| ^ (2 * (n : ℝ) - 1)) *
          (|q.1| / |q.2|) ^ (b0c n ^ 2)) := by ring
    _ = (3 * (n : ℝ) * Real.exp (1/2)) * |(toUV n q).1| ^ (b0c n ^ 2) := by
      rw [gt35_lapseWeight_cancel hn hv]
      dsimp only [toUV]
      ring

end CriticalCollapse.Prio15
