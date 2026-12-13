module

public import CriticalCollapse.Proofs.BnChainB.Backward

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set Function DoubleNull

/-- Graph nodes BNCD-Z and BNCD-CH (BNCD-CLOSE §§3.3 and 3.5).
First-order bounds in a native chart imply first-order bounds in the
retained chart. The physical lapse identity gives the logarithmic
Jacobian correction, and the derivative is read on the original
domains even at closed corners. -/
theorem bncdZ_first_order_chart_transfer
    {Λ K M : ℝ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    {D P : Set (ℝ × ℝ)} {J : Set ℝ} {χ : ℝ → ℝ}
    {Ω r φ Ωξ rξ φξ : ℝ × ℝ → ℝ}
    (hD : IsDoubleNullSolution 3 Λ D Ω r φ) (hP : IsDoubleNullSolution 3 Λ P Ωξ rξ φξ)
    (hJ : UniqueDiffOn ℝ J) (hχ : ContDiffOn ℝ 2 χ J)
    (hProj : MapsTo Prod.snd D J) (hMap : MapsTo (fun p : ℝ × ℝ => (p.1,χ p.2)) D P)
    (hChart : ∀ v ∈ J, K⁻¹ ≤ derivWithin χ J v ∧ derivWithin χ J v ≤ K ∧
      |iteratedDerivWithin 2 χ J v| ≤ K)
    (hFields : ∀ p ∈ D,
      Ω p = paperChartLapse J χ Ωξ p ∧
      r p = paperChartField χ rξ p ∧ φ p = paperChartField χ φξ p)
    (hRows : ∀ p ∈ D,
      M⁻¹ ≤ Ω p ∧ Ω p ≤ M ∧ 0 ≤ r p ∧ r p ≤ M ∧
      |partialV D r p| + |partialV D φ p| + |partialV D (fun q => Real.log (Ω q)) p| ≤ M) :
    let C := K*(M+K^2)
    ∀ p ∈ D, let q := (p.1,χ p.2)
      C⁻¹ ≤ Ωξ q ∧ Ωξ q ≤ C ∧ 0 ≤ rξ q ∧ rξ q ≤ C ∧
      |partialV P rξ q| + |partialV P φξ q| + |partialV P (fun z => Real.log (Ωξ z)) q| ≤ C := by
  intro C p hp q
  have hK0 := zero_lt_one.trans_le hK
  have hM0 := zero_lt_one.trans_le hM
  let j := derivWithin χ J
  let g := fun v => Real.log (j v)
  have hPos (v : ℝ) (hv : v ∈ J) : 0 < j v :=
    (inv_pos.mpr hK0).trans_le (hChart v hv).1
  have hpJ := hProj hp
  have hj := hPos _ hpJ
  have hCdJ : ContDiffOn ℝ 1 j J := hχ.derivWithin hJ (by norm_num)
  have hg : ContDiffOn ℝ 1 g J := hCdJ.log (fun v hv => (hPos v hv).ne')
  have hDer : HasDerivWithinAt χ (j p.2) J p.2 :=
    (hχ.differentiableOn (by norm_num) _ hpJ).hasDerivWithinAt
  have hPull {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f P) :
      partialV D (paperChartField χ f) p = j p.2 * partialV P f q :=
    (partial_comp_reparam (a := id) (I := univ) (hD.2.1 p hp)
      (fun _ _ => mem_univ _) hProj hMap (hasDerivWithinAt_id _ _) hDer
      (hf.differentiableOn (by norm_num) _ (hMap hp))).2
  have hR := (partialV_congr (fun z hz => (hFields z hz).2.1) hp).trans
    (hPull (hP.2.2.2.1.of_le (by norm_num)))
  have hPhi := (partialV_congr (fun z hz => (hFields z hz).2.2) hp).trans
    (hPull (hP.2.2.2.2.1.of_le (by norm_num)))
  let ell := fun z => Real.log (Ωξ z)
  have hEll : ContDiffOn ℝ 1 ell P :=
    (hP.2.2.1.of_le (by norm_num)).log (fun z hz => (hP.2.2.2.2.2.1 z hz).ne')
  have hLogId : EqOn (fun z => Real.log (Ω z))
      (fun z => paperChartField χ ell z + g z.2) D := by
    intro z hz
    change Real.log (Ω z) = _
    rw [(hFields z hz).1]
    exact Real.log_mul (hP.2.2.2.2.2.1 _ (hMap hz)).ne' (hPos _ (hProj hz)).ne'
  have hComp : DifferentiableWithinAt ℝ (paperChartField χ ell) D p :=
    (hEll.differentiableOn (by norm_num) _ (hMap hp)).comp p
      (differentiableWithinAt_fst.prodMk
        ((hχ.differentiableOn (by norm_num) _ hpJ).comp p differentiableWithinAt_snd hProj)) hMap
  have hgDer := (hg.differentiableOn (by norm_num) _ hpJ).hasDerivWithinAt
  have hgComp := hgDer.comp_hasFDerivWithinAt p (hasFDerivWithinAt_snd (𝕜 := ℝ)) hProj
  have hgV := partialV_eq_of_hasFDerivWithinAt hgComp (hD.2.1 p hp)
  have hgV' : partialV D (g ∘ Prod.snd) p = derivWithin g J p.2 := by
    simpa using hgV
  have hLog : partialV D (fun z => Real.log (Ω z)) p =
      j p.2 * partialV P ell q + derivWithin g J p.2 := by
    rw [partialV_congr hLogId hp]
    change partialV D (fun z => paperChartField χ ell z + (g ∘ Prod.snd) z) p = _
    rw [partialV_add (hD.2.1 p hp) hComp hgComp.differentiableWithinAt,hPull hEll,hgV']
  have hgBound : |derivWithin g J p.2| ≤ K^2 := by
    have hIter : derivWithin j J p.2 = iteratedDerivWithin 2 χ J p.2 := by
      rw [show 2 = 1+1 by norm_num,iteratedDerivWithin_succ,iteratedDerivWithin_one]
    rw [derivWithin.log (hCdJ.differentiableOn (by norm_num) _ hpJ) hj.ne' (hJ _ hpJ),
      hIter,abs_div,abs_of_pos hj]
    apply (div_le_iff₀ hj).mpr
    calc
      _ ≤ K := (hChart _ hpJ).2.2
      _ = K^2*K⁻¹ := by field_simp
      _ ≤ K^2*j p.2 := mul_le_mul_of_nonneg_left (hChart _ hpJ).1 (sq_nonneg _)
  obtain ⟨hLow,hUpper,hrLow,hrUpper,hBound⟩ := hRows p hp
  have hSize : j p.2*(|partialV P rξ q|+|partialV P φξ q|+|partialV P ell q|) ≤ M+K^2 := by
    have hAbsR : |partialV D r p| = j p.2*|partialV P rξ q| := by rw [hR,abs_mul,abs_of_pos hj]
    have hAbsP : |partialV D φ p| = j p.2*|partialV P φξ q| := by rw [hPhi,abs_mul,abs_of_pos hj]
    have hAbsL : j p.2*|partialV P ell q| ≤
        |partialV D (fun z => Real.log (Ω z)) p|+|derivWithin g J p.2| := by
      have he : j p.2 * partialV P ell q =
          partialV D (fun z => Real.log (Ω z)) p - derivWithin g J p.2 := by linarith only [hLog]
      rw [← abs_of_pos hj,← abs_mul,he]
      simpa only [sub_eq_add_neg,abs_neg] using
        abs_add_le (partialV D (fun z => Real.log (Ω z)) p) (-derivWithin g J p.2)
    simp only [mul_add]
    linarith only [hAbsR,hAbsP,hAbsL,hBound,hgBound]
  have hSum : |partialV P rξ q|+|partialV P φξ q|+|partialV P ell q| ≤ C := by
    apply (inv_mul_le_iff₀ hK0).mp
    exact (mul_le_mul_of_nonneg_right (hChart _ hpJ).1 (by positivity)).trans hSize
  have hCM : M ≤ C := by
    calc
      M ≤ M+K^2 := le_add_of_nonneg_right (sq_nonneg _)
      _ ≤ C := le_mul_of_one_le_left (by positivity) hK
  have hCK : K*M ≤ C := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hK0.le
  have hLapse : Ωξ q = Ω p / j p.2 :=
    (eq_div_iff hj.ne').mpr (hFields p hp).1.symm
  have hrEq : rξ q = r p := (hFields p hp).2.1.symm
  rw [hLapse,hrEq]
  refine ⟨?_,?_,hrLow,hrUpper.trans hCM,hSum⟩
  · calc
      C⁻¹ ≤ (K*M)⁻¹ := inv_anti₀ (mul_pos hK0 hM0) hCK
      _ = M⁻¹/K := by rw [mul_inv]; ring
      _ ≤ Ω p/j p.2 := div_le_div₀ ((inv_nonneg.mpr hM0.le).trans hLow) hLow hj (hChart _ hpJ).2.1
  · apply le_trans (b := M/K⁻¹) (div_le_div₀ hM0.le
      hUpper (inv_pos.mpr hK0) (hChart _ hpJ).1)
    rwa [div_inv_eq_mul,mul_comm]

end CriticalCollapse.BnChainB
