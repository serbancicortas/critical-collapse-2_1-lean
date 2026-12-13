module

public import CriticalCollapse.Proofs.Mgd230.Analysis

@[expose] public section
namespace CriticalCollapse.Mgd230
open Set MeasureTheory

/-- Graph node MG-DOMAIN (MASS-GAP L308): normalized time remaining to the
singular centre is bounded by twice the outer radius. GT-08(d) compares the
centre integrand with the outgoing derivative along the initial slice. -/
theorem mgDomain_timeWidth {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment k Λ R φd D Ω r φ) (hΛ : Λ < 0)
    {a u₀ : ℝ} (hDp : Mg155.deltaP a ⊆ D) (hu : u₀ ∈ Ico 0 a) :
    Mg155.uB D r a - Mg155.uB D r u₀ ≤ 2 * r (u₀,a) := by
  have ha : 0 ≤ a := hu.1.trans hu.2.le
  have sol := hd.2.2.2.2.2.1
  have hr1 : ContDiffOn ℝ 1 r D := sol.2.2.2.1.of_le (by
    have hk := sol.1; norm_cast; omega)
  have hc := (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hr1) sol.2.1).continuousOn
  have hs : ∀ t ∈ uIcc u₀ a, (u₀,t) ∈ D := by
    intro t ht
    rw [uIcc_of_le hu.2.le] at ht
    exact slice_mem hDp hu ht
  have hiOut : IntervalIntegrable (fun t => partialV D r (u₀,t)) volume u₀ a :=
    (hc.comp (continuous_const.prodMk continuous_id).continuousOn hs).intervalIntegrable
  have hi := centre_intervalIntegrable hd hDp hΛ ha
  have h0u := hi.mono_set (uIcc_subset_uIcc_left
    (show u₀ ∈ uIcc 0 a by rw [uIcc_of_le ha]; exact ⟨hu.1,hu.2.le⟩))
  have hi' : IntervalIntegrable (fun t => 2 * partialV D r (t,t)) volume u₀ a :=
    h0u.symm.trans hi
  have hm := intervalIntegral.integral_mono_on_of_le_Ioo hu.2.le hi'
    (hiOut.const_mul 2) (fun t ht => by
      have htI : t ∈ Ico 0 a := ⟨hu.1.trans ht.1.le,ht.2⟩
      have hb := (BpMon4.gt08_diagonalLowerBound hd hΛ
        (slice_mem hDp hu ⟨ht.1.le,ht.2.le⟩) (hDp (Mg155.diag_mem_deltaP htI))).1
      linarith)
  have hz : r (u₀,u₀) = 0 :=
    (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨le_rfl,hu.2.le⟩)).2.mpr rfl
  have heOut : (∫ t in u₀..a, 2 * partialV D r (u₀,t)) = 2 * r (u₀,a) := by
    rw [intervalIntegral.integral_const_mul,
      Energy2.integral_partialV_segment sol.2.1 hr1 hs,hz,sub_zero]
  rw [heOut] at hm
  have he := intervalIntegral.integral_interval_sub_left hi h0u
  change (∫ s in (0 : ℝ)..a, 2 * partialV D r (s,s)) -
    (∫ s in (0 : ℝ)..u₀, 2 * partialV D r (s,s)) ≤ _
  rw [he]
  exact hm

end CriticalCollapse.Mgd230
