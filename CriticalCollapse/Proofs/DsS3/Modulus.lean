module

public import CriticalCollapse.Proofs.DsS3.OperatorFormulas
public import CriticalCollapse.Proofs.DsS3.KernelMoments

/-! # The weighted input-modulus estimate in C3X-DS
Source: L.246–254. A single argument handles
translation differences and affine dilation differences, using their slice bounds.
-/

@[expose] public section
namespace CriticalCollapse.DsS3
open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.SideS CriticalCollapse.SideS2 CriticalCollapse.SideS3

/-- Graph node C3X-DS (L.249–250): an upper bound on all normalised slice
values bounds the literal slice maximum. -/
lemma sliceMax_le_of_bound {H : ℝ × ℝ → ℝ} {ρ t σ C : ℝ}
    (hb : ∀ u ∈ Icc (-1:ℝ) 1, |H (σ,t+(ρ-σ)*u)| ≤ C) :
    sliceMax H ρ t σ ≤ C := by
  apply csSup_le
  · exact (show (Icc (-1:ℝ) 1).Nonempty from ⟨0,by norm_num⟩).image _
  · rintro b ⟨u,hu,rfl⟩
    exact hb u hu

/-- Graph node C3X-DS (L.249–254): the common weighted slice integral is
integrable for continuous input on the sideways past. -/
lemma intervalIntegrable_dsWeight_slice (isS : Bool) {ρ t : ℝ} (hρ : 0 < ρ)
    {H : ℝ × ℝ → ℝ} (hH : ContinuousOn H (sideTriangle (t-ρ) (2*ρ))) :
    IntervalIntegrable (fun σ => dsWeight isS ρ σ*sliceMax H ρ t σ) volume 0 ρ := by
  cases isS
  · simpa [dsWeight] using (continuousOn_sliceMax hρ.le hH).intervalIntegrable_of_Icc hρ.le
  · exact intervalIntegrable_wl hρ hH

/-- Graph node C3X-DS (L.249–254), intermediate analytic estimate: if input
has β bound `g h^β` everywhere and weighted bound `w σ^(-1/2)h^α` for
`σ ≥ 2h`, every first formula is at most `(10/3)√ρ h^α(g+w)`. -/
theorem firstFormula_modulus_of_slice_bounds {ρ t h α g w : ℝ} (hρ : 0 < ρ)
    (hh : 0 < h) (hg : 0 ≤ g) (hw : 0 ≤ w) (isS radial : Bool)
    {H : ℝ × ℝ → ℝ} (hH : ContinuousOn H (sideTriangle (t-ρ) (2*ρ)))
    (hsmall : ∀ q ∈ sideTriangle (t-ρ) (2*ρ), |H q| ≤ g*h^(α-1/2))
    (hlarge : ∀ q ∈ sideTriangle (t-ρ) (2*ρ), 2*h ≤ q.1 →
      |H q| ≤ w*q.1^(-(1/2:ℝ))*h^α) :
    |firstFormula isS radial H (ρ,t)| ≤ (10/3)*sqrt ρ*h^α*(g+w) := by
  let a := min (2*h) ρ
  have ha0 : 0 ≤ a := le_min (by positivity) hρ.le
  have haρ : a ≤ ρ := min_le_right _ _
  have hah : a ≤ 2*h := min_le_left _ _
  have hi := intervalIntegrable_dsWeight_slice isS hρ hH
  have hia := hi.mono_set (by
    rw [uIcc_of_le ha0,uIcc_of_le hρ.le]
    exact Icc_subset_Icc le_rfl haρ)
  have hiaρ := hi.mono_set (by
    rw [uIcc_of_le haρ,uIcc_of_le hρ.le]
    exact Icc_subset_Icc ha0 le_rfl)
  have hiW : IntervalIntegrable (dsWeight isS ρ) volume 0 a := by
    simpa using intervalIntegrable_dsWeight_mul_rpow isS hρ ha0 haρ (q := 0) (by norm_num)
  have hsmallInt : (∫ σ in (0:ℝ)..a, dsWeight isS ρ σ*sliceMax H ρ t σ) ≤
      3*sqrt ρ*sqrt h*(g*h^(α-1/2)) := by
    calc
      _ ≤ ∫ σ in (0:ℝ)..a, dsWeight isS ρ σ*(g*h^(α-1/2)) := by
        apply intervalIntegral.integral_mono_on ha0 hia (hiW.mul_const _)
        intro σ hσ
        have hsρ : σ ∈ Icc 0 ρ := ⟨hσ.1,hσ.2.trans haρ⟩
        apply mul_le_mul_of_nonneg_left _ (dsWeight_nonneg isS hσ.1 hsρ.2)
        exact sliceMax_le_of_bound (fun u hu => hsmall _ (slice_mem hsρ hu))
      _ = (∫ σ in (0:ℝ)..a, dsWeight isS ρ σ)*(g*h^(α-1/2)) :=
        intervalIntegral.integral_mul_const _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (c3xDS_smallMoment_all isS hρ ha0 haρ hh.le hah) (by positivity)
  have hiPow := intervalIntegrable_dsWeight_mul_rpow isS hρ hρ.le le_rfl
    (q := -(1/2:ℝ)) (by norm_num)
  have hiPowA := hiPow.mono_set (by
    rw [uIcc_of_le haρ,uIcc_of_le hρ.le]
    exact Icc_subset_Icc ha0 le_rfl)
  have hlargeInt : (∫ σ in a..ρ, dsWeight isS ρ σ*sliceMax H ρ t σ) ≤
      (10/3)*sqrt ρ*(w*h^α) := by
    by_cases haeq : a = ρ
    · rw [haeq,intervalIntegral.integral_same]
      positivity
    have h2 : 2*h ≤ ρ := by
      by_contra hnot
      have he : a = ρ := min_eq_right (le_of_lt (lt_of_not_ge hnot))
      exact haeq he
    have haeq2 : a = 2*h := min_eq_left h2
    have hmono : (∫ σ in a..ρ, dsWeight isS ρ σ*σ^(-(1/2:ℝ))) ≤
        ∫ σ in (0:ℝ)..ρ, dsWeight isS ρ σ*σ^(-(1/2:ℝ)) := by
      apply intervalIntegral.integral_mono_interval ha0 haρ le_rfl _ hiPow
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
      exact mul_nonneg (dsWeight_nonneg isS hσ.1.le hσ.2) (Real.rpow_nonneg hσ.1.le _)
    calc
      _ ≤ ∫ σ in a..ρ, (dsWeight isS ρ σ*σ^(-(1/2:ℝ)))*(w*h^α) := by
        apply intervalIntegral.integral_mono_on haρ hiaρ (hiPowA.mul_const _)
        intro σ hσ
        have hsρ : σ ∈ Icc 0 ρ := ⟨ha0.trans hσ.1,hσ.2⟩
        have hs : sliceMax H ρ t σ ≤ w*σ^(-(1/2:ℝ))*h^α :=
          sliceMax_le_of_bound (fun u hu => hlarge _ (slice_mem hsρ hu) (by
            change 2*h ≤ σ
            rw [← haeq2]
            exact hσ.1))
        have hm := mul_le_mul_of_nonneg_left hs (dsWeight_nonneg isS hsρ.1 hsρ.2)
        convert hm using 1; ring
      _ = (∫ σ in a..ρ, dsWeight isS ρ σ*σ^(-(1/2:ℝ)))*(w*h^α) :=
        intervalIntegral.integral_mul_const _ _
      _ ≤ (∫ σ in (0:ℝ)..ρ, dsWeight isS ρ σ*σ^(-(1/2:ℝ)))*(w*h^α) :=
        mul_le_mul_of_nonneg_right hmono (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (c3xDS_largeMoment_all isS hρ) (by positivity)
  have hpow : sqrt h*h^(α-1/2) = h^α := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hh]
    congr 1
    ring
  calc
    _ ≤ ∫ σ in (0:ℝ)..ρ, dsWeight isS ρ σ*sliceMax H ρ t σ :=
      firstFormula_weightedBound hρ isS radial hH
    _ = (∫ σ in (0:ℝ)..a, dsWeight isS ρ σ*sliceMax H ρ t σ)+
        ∫ σ in a..ρ, dsWeight isS ρ σ*sliceMax H ρ t σ :=
      (intervalIntegral.integral_add_adjacent_intervals hia hiaρ).symm
    _ ≤ 3*sqrt ρ*sqrt h*(g*h^(α-1/2))+(10/3)*sqrt ρ*(w*h^α) :=
      add_le_add hsmallInt hlargeInt
    _ = 3*sqrt ρ*g*h^α+(10/3)*sqrt ρ*w*h^α := by
      calc
        _ = 3*sqrt ρ*g*(sqrt h*h^(α-1/2))+(10/3)*sqrt ρ*w*h^α := by ring
        _ = _ := by rw [hpow]
    _ ≤ _ := by nlinarith [mul_nonneg (Real.sqrt_nonneg ρ) (mul_nonneg hg (Real.rpow_nonneg hh.le α))]

end CriticalCollapse.DsS3
