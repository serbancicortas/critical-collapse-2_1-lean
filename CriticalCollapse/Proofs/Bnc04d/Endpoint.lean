module

public import CriticalCollapse.Proofs.Bnc04c.Localization
public import CriticalCollapse.Proofs.Bnc04c.BoundedCarrier
public import CriticalCollapse.Proofs.Bnc04b.KernelComparison
public import CriticalCollapse.Proofs.Bnc04b.FlatSecondBound

@[expose] public section

namespace CriticalCollapse.Bnc04d

open Set MeasureTheory Filter Topology Bnc04b Bnc04c

/-- Graph node BNC09-04, : integrability of
the endpoint weight from a nonvanishing monotone radius derivative. The
radius may vanish at either endpoint. This lemma is used with p=1/2,3/2,5/2. -/
theorem bnc0904_endpoint_integrable {l h p m : ℝ} (hlh : l ≤ h)
    (hp : 0 < p) (hm : 0 < m) {R dR F : ℝ → ℝ}
    (hR : ContinuousOn R (Icc l h)) (hF : ContinuousOn F (Icc l h))
    (hd : ∀ t ∈ Ioo l h, HasDerivAt R (dR t) t)
    (hpos : ∀ t ∈ Ioo l h, 0 < R t)
    (hsign : (∀ t ∈ Ioo l h, m ≤ dR t) ∨ (∀ t ∈ Ioo l h, dR t ≤ -m)) :
    IntervalIntegrable (fun t => (R t)^(p-1)*F t/2) volume l h := by
  have hc : ContinuousOn (fun t => (R t)^p) (Icc l h) :=
    hR.rpow_const (fun _ _ => Or.inr hp.le)
  have hdP : ∀ t ∈ Ioo l h,
      HasDerivAt (fun t => (R t)^p) (dR t*p*(R t)^(p-1)) t :=
    fun t ht => (hd t ht).rpow_const (Or.inl (hpos t ht).ne')
  have hi : IntervalIntegrable (fun t => |dR t| *p*(R t)^(p-1)) volume l h := by
    rcases hsign with hs | hs
    · have hi := intervalIntegral.intervalIntegrable_deriv_of_nonneg
        (a := l) (b := h) (g := fun t => (R t)^p) (g' := fun t => dR t*p*(R t)^(p-1))
        (by simpa only [uIcc_of_le hlh] using hc)
        (by simpa only [min_eq_left hlh,max_eq_right hlh] using hdP)
        (by
          intro t ht
          have ht' : t ∈ Ioo l h := by simpa only [min_eq_left hlh,max_eq_right hlh] using ht
          exact mul_nonneg (mul_nonneg (hm.le.trans (hs t ht')) hp.le)
            (Real.rpow_nonneg (hpos t ht').le _))
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hlh] at hi ⊢
      apply hi.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [abs_of_nonneg (hm.le.trans (hs t ht))]
    · have hi := intervalIntegral.intervalIntegrable_deriv_of_nonneg
        (a := l) (b := h) (g := fun t => -((R t)^p)) (g' := fun t => -(dR t*p*(R t)^(p-1)))
        (by
          rw [uIcc_of_le hlh]
          intro t ht
          exact (hc t ht).neg)
        (by
          intro t ht
          exact (hdP t (by simpa only [min_eq_left hlh,max_eq_right hlh] using ht)).neg)
        (by
          intro t ht
          have ht' : t ∈ Ioo l h := by simpa only [min_eq_left hlh,max_eq_right hlh] using ht
          have hrp := Real.rpow_nonneg (hpos t ht').le (p-1)
          have hneg : dR t ≤ 0 := (hs t ht').trans (by linarith)
          exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hneg hp.le) hrp))
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hlh] at hi ⊢
      apply hi.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [abs_of_nonpos ((hs t ht).trans (by linarith))]
      ring
  obtain ⟨S,hS⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  have hiM := hi.const_mul (S/(2*(m*p)))
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hlh] at hiM ⊢
  have hcont : ContinuousOn (fun t => (R t)^(p-1)*F t/2) (Ioo l h) :=
    (((hR.mono Ioo_subset_Icc_self).rpow_const
      (fun t ht => Or.inl (hpos t ht).ne')).mul
      (hF.mono Ioo_subset_Icc_self)).div_const 2
  apply hiM.mono' (hcont.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hmag : m ≤ |dR t| := by
    rcases hsign with hs | hs
    · exact (hs t ht).trans (le_abs_self _)
    · exact le_trans (by linarith [hs t ht]) (neg_le_abs _)
  have hpow := Real.rpow_nonneg (hpos t ht).le (p-1)
  have hf := hS t (Ioo_subset_Icc_self ht)
  have hS0 : 0 ≤ S := (norm_nonneg (F t)).trans hf
  rw [Real.norm_eq_abs] at hf
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hpow, abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    (R t)^(p-1)*|F t|/2 ≤ (R t)^(p-1)*S/2 := by gcongr
    _ ≤ S/(2*(m*p))*(|dR t| *p*(R t)^(p-1)) := by
      have hfac : S/2 ≤ S/(2*(m*p))*(|dR t| *p) := by
        rw [div_mul_eq_mul_div,le_div_iff₀ (show 0 < 2*(m*p) by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hmag hS0]
      nlinarith [mul_le_mul_of_nonneg_right hfac hpow]

/-- Graph node BNC09-04, : the weighted
transport formula reaches both closed endpoints, including a zero-radius
corner, under qualitative continuity and the source slope bounds. -/
theorem bnc0904_closed_weighted_transport {l h p m : ℝ} (hlh : l ≤ h)
    (hp : 0 < p) (hm : 0 < m) {R T dR dT F : ℝ → ℝ}
    (hR : ContinuousOn R (Icc l h)) (hT : ContinuousOn T (Icc l h))
    (hF : ContinuousOn F (Icc l h))
    (hdR : ∀ t ∈ Ioo l h, HasDerivAt R (dR t) t)
    (hdT : ∀ t ∈ Ioo l h, HasDerivAt T (dT t) t)
    (hpos : ∀ t ∈ Ioo l h, 0 < R t)
    (hsign : (∀ t ∈ Ioo l h, m ≤ dR t) ∨ (∀ t ∈ Ioo l h, dR t ≤ -m))
    (he : ∀ t ∈ Ioo l h, 2*R t*dT t = -2*p*dR t*T t + F t) :
    (R h)^p*T h = (R l)^p*T l +
      ∫ t in l..h, (R t)^(p-1)*F t/2 := by
  have hc := (hR.rpow_const (fun _ _ => Or.inr hp.le)).mul hT
  have hi := bnc0904_endpoint_integrable hlh hp hm hR hF hdR hpos hsign
  have hd : ∀ t ∈ Ioo l h, HasDerivAt (fun t => (R t)^p*T t)
      ((R t)^(p-1)*F t/2) t := by
    intro t ht
    exact (bnc0904_weighted_derivative (hdR t ht).hasDerivWithinAt
      (hdT t ht).hasDerivWithinAt (hpos t ht) (he t ht)).hasDerivAt
      (show (Set.univ : Set ℝ) ∈ 𝓝 t from Filter.univ_mem)
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlh hc hd hi
  change (∫ t in l..h, (R t)^(p-1)*F t/2) = (R h)^p*T h - (R l)^p*T l at hf
  linarith

end CriticalCollapse.Bnc04d
