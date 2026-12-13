module

public import CriticalCollapse.Proofs.O2Chain.SourceAverage

@[expose] public section

namespace CriticalCollapse.Cond.O2M2

open Set MeasureTheory O2Chain

noncomputable def ell (x : ℝ) : ℝ := 1 + Real.log (1 / x)

theorem ell_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : ell y ≤ ell x := by
  unfold ell
  exact add_le_add_right (Real.log_le_log (one_div_pos.mpr (hx.trans_le hxy))
    (one_div_le_one_div_of_le hx hxy)) _

theorem one_le_ell {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) : 1 ≤ ell x := by
  simpa [ell] using ell_antitone hx hx1

/-- The source integrals are nonnegative, and their logarithmic ratio on a
nontrivial characteristic is bounded by the logarithm at the observation. -/
theorem sourceAverage {a t c2 d2 rate B CJ N ε : ℝ} {g ge J Q Je Qe : ℝ → ℝ}
    (ha : 0 < a) (hat : a ≤ t) (ht : t ≤ 1) (hc2 : 0 ≤ c2)
    (hrate : 0 < rate) (hB : 0 < B) (hCJ : 0 ≤ CJ) (hN : 0 ≤ N) (he : 0 ≤ ε)
    (hcap : ε * ell a ≤ N)
    (hk : |(d2 - c2) * (d2 + 2)| ≤ 6 * ε)
    (hg : ContinuousOn g (Icc a t)) (hge : ContinuousOn ge (Icc a t))
    (hJ : ContinuousOn J (Icc a t)) (hQ : ContinuousOn Q (Icc a t))
    (hJe : ContinuousOn Je (Icc a t)) (hQe : ContinuousOn Qe (Icc a t))
    (hdata : ∀ s ∈ Icc a t,
      g s ∈ Icc (B⁻¹ * s ^ (-(c2 * (d2 + 1)))) (B * s ^ (-(c2 * (d2 + 1)))) ∧
      0 < ge s ∧ |Real.log (ge s / g s)| ≤ B * ε * ell s)
    (hJQ : ∀ s ∈ Icc a t, |J s| + |Q s| ≤ B)
    (hF : ∀ s ∈ Icc a t, |(Je s - Qe s) - (J s - Q s)| ≤ CJ * ε) :
    let k := c2 * (d2 + 2)
    let ke := d2 * (d2 + 2)
    let W := ∫ s in a..t, rate * s * g s * s ^ k / Real.exp (J s - Q s)
    let We := ∫ s in a..t, rate * s * ge s * s ^ ke / Real.exp (Je s - Qe s)
    let D := 6 + B + CJ
    let m := rate * B⁻¹ * Real.exp (-B)
    let M := rate * B * Real.exp B
    let A := Real.exp (2 * (D * N)) * D * (1 + M / m / (1 + c2 + 1))
    0 ≤ W ∧ 0 ≤ We ∧
      (a < t → 0 < W ∧ 0 < We ∧ |Real.log (We / W)| ≤ A * ε * ell t) := by
  intro k ke W We D m M A
  let w := fun s => rate * s * g s * s ^ k / Real.exp (J s - Q s)
  let f := fun s => Real.log (ge s / g s) + (ke - k) * Real.log s -
    ((Je s - Qe s) - (J s - Q s))
  have hs0 (s : ℝ) (hs : s ∈ Icc a t) := ha.trans_le hs.1
  have hgs (s : ℝ) (hs : s ∈ Icc a t) : 0 < g s :=
    (mul_pos (inv_pos.mpr hB) (Real.rpow_pos_of_pos (hs0 s hs) _)).trans_le (hdata s hs).1.1
  have hdc : 0 ≤ D := by dsimp [D]; positivity
  have hm : 0 < m := by dsimp [m]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hkc : ke - k = (d2 - c2) * (d2 + 2) := by dsimp [ke, k]; ring
  have hf (s : ℝ) (hs : s ∈ Icc a t) : |f s| ≤ D * ε * ell s := by
    have hs1 := hs.2.trans ht
    have hell := one_le_ell (hs0 s hs) hs1
    have hl : |Real.log s| ≤ ell s := by
      rw [abs_of_nonpos (Real.log_nonpos (hs0 s hs).le hs1)]
      simp [ell, one_div, Real.log_inv]
    have hpow : |(ke - k) * Real.log s| ≤ 6 * ε * ell s := by
      rw [abs_mul, hkc]
      exact mul_le_mul hk hl (abs_nonneg _) (by positivity)
    have hdiff := (hF s hs).trans (le_mul_of_one_le_right (mul_nonneg hCJ he) hell)
    dsimp only [f, D]
    calc
      _ ≤ |Real.log (ge s / g s)| + |(ke - k) * Real.log s| +
          |(Je s - Qe s) - (J s - Q s)| :=
        (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ _ := by linarith only [(hdata s hs).2.2, hpow, hdiff]
  have hw : ContinuousOn w (Icc a t) :=
    (((continuousOn_id.const_mul rate).mul hg).mul
      (continuousOn_id.rpow_const (fun s hs => Or.inl (hs0 s hs).ne'))).div
        (Real.continuous_exp.comp_continuousOn (hJ.sub hQ)) (fun _ _ => (Real.exp_pos _).ne')
  have hfc : ContinuousOn f (Icc a t) := by
    exact (((hge.div hg (fun s hs => (hgs s hs).ne')).log
      (fun s hs => (div_pos (hdata s hs).2.1 (hgs s hs)).ne')).add
      ((continuousOn_id.log (fun s hs => (hs0 s hs).ne')).const_mul (ke - k))).sub
      ((hJe.sub hQe).sub (hJ.sub hQ))
  have hW (s : ℝ) (hs : s ∈ Icc a t) : m * s ^ (1 + c2) ≤ w s ∧ w s ≤ M * s ^ (1 + c2) := by
    have h := o2M2_sourceWeight_comparable s c2 d2 rate B B (g s) (J s) (Q s)
      (hs0 s hs) hrate hB (hdata s hs).1.1 (hdata s hs).1.2 (hJQ s hs)
    have hexp : -(J s - Q s) = -J s + Q s := by ring
    simpa only [m, M, w, k, div_eq_mul_inv, ← Real.exp_neg, hexp] using h
  have hWe : We = ∫ s in a..t, w s * Real.exp (f s) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hat]
    intro s hs
    have hp := hs0 s hs
    have hgs' := hgs s hs
    have hge' := (hdata s hs).2.1
    have hrpow : Real.exp ((ke - k) * Real.log s) = s ^ ke / s ^ k := by
      rw [mul_comm, ← Real.rpow_def_of_pos hp, Real.rpow_sub hp]
    have hfactor : Real.exp (f s) =
        (ge s / g s * (s ^ ke / s ^ k)) /
          (Real.exp (Je s - Qe s) / Real.exp (J s - Q s)) := by
      dsimp only [f]
      rw [Real.exp_sub (Real.log (ge s / g s) + (ke - k) * Real.log s),
        Real.exp_add, Real.exp_log (div_pos hge' hgs'), hrpow, Real.exp_sub]
    dsimp only [w]
    rw [hfactor]
    field_simp
  have hwpos (s : ℝ) (hs : s ∈ Icc a t) : 0 < w s :=
    (mul_pos hm (Real.rpow_pos_of_pos (hs0 s hs) _)).trans_le (hW s hs).1
  have hwepos (s : ℝ) (hs : s ∈ Icc a t) : 0 < w s * Real.exp (f s) :=
    mul_pos (hwpos s hs) (Real.exp_pos _)
  refine ⟨intervalIntegral.integral_nonneg hat (fun s hs => (hwpos s hs).le),
    hWe.symm ▸ intervalIntegral.integral_nonneg hat (fun s hs => (hwepos s hs).le), ?_⟩
  intro hst
  have haI : a ∈ Icc a t := ⟨le_rfl, hat⟩
  have hWp : 0 < W :=
    intervalIntegral.integral_pos hst hw (fun s hs => (hwpos s (Ioc_subset_Icc_self hs)).le)
      ⟨a, haI, hwpos a haI⟩
  have hWep : 0 < We := hWe.symm ▸
    intervalIntegral.integral_pos hst (hw.mul (Real.continuous_exp.comp_continuousOn hfc))
      (fun s hs => (hwepos s (Ioc_subset_Icc_self hs)).le) ⟨a, haI, hwepos a haI⟩
  refine ⟨hWp, hWep, ?_⟩
  rw [hWe]
  convert o2M2_concentratedLogAverage ha hst ht (by linarith : -1 < 1 + c2)
    hm hM hdc he (mul_nonneg hdc hN) hw hfc (fun s hs => (hW s hs).1)
    (fun s hs => (hW s hs).2) hf
    (by simpa only [mul_assoc, ell] using mul_le_mul_of_nonneg_left hcap hdc) using 1
  dsimp only [A, ell]
  ring

end CriticalCollapse.Cond.O2M2
