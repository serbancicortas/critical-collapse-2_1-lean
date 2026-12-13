module

public import CriticalCollapse.Proofs.BpChainB.LocalEstimates

@[expose] public section
namespace CriticalCollapse.BpChainC.General
open Set MeasureTheory Model2

/-- BP-PERT-LOC,: Ray-v and compactness
give a uniform linear height bound for the actual lapse increment on every
fixed regular rectangle. The derivative domain remains the solution domain. -/
theorem bpPertLoc_gamma_height {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    {L a b vTop : ℝ} (hs : IsDoubleNullSolution 2 (-L) D O r phi)
    (hvTop : 0 ≤ vTop) (hKD : Icc a b ×ˢ Icc 0 vTop ⊆ D)
    (hr : ∀ q ∈ Icc a b ×ˢ Icc 0 vTop, 0 < r q)
    (hrv : ∀ q ∈ Icc a b ×ˢ Icc 0 vTop, 0 < partialV D r q) :
    ∃ C > 0, ∀ q ∈ Icc a b ×ˢ Icc 0 vTop,
      |renormLapse D O r q-renormLapse D O r (q.1,0)| ≤ C*q.2 := by
  let K := Icc a b ×ˢ Icc 0 vTop
  let gamma := renormLapse D O r
  let F := fun q => renormDvPhi D r phi q ^ 2 * partialV D r q
  have hgc : ContinuousOn gamma K := BpChainB.gamma_continuousOn hs hKD (fun q hq => (hrv q hq).ne')
  have htc := BpChainB.theta_continuousOn hs hKD (fun q hq => (hrv q hq).ne')
  have hvc := (DoubleNull.contDiffOn_partialV (n := 0) (hs.2.2.2.1.of_le (by norm_num)) hs.2.1).continuousOn.mono hKD
  have hFc : ContinuousOn F K := (htc.pow 2).mul hvc
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hgc.abs
  obtain ⟨N,hN⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hFc.abs
  let B := |M|+1
  let A := |N|+1
  have hB : 0 < B := by dsimp [B]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hgBound : ∀ q ∈ K, gamma q ≤ B := by
    intro q hq
    exact (le_abs_self _).trans ((hM (mem_image_of_mem _ hq)).trans
      ((le_abs_self M).trans (by dsimp [B]; linarith)))
  have hFBound : ∀ q ∈ K, |F q| ≤ A := by
    intro q hq
    exact (hN (mem_image_of_mem _ hq)).trans ((le_abs_self N).trans (by dsimp [A]; linarith))
  refine ⟨B*A,mul_pos hB hA,?_⟩
  intro q hq
  have hq0 : (q.1,(0 : ℝ)) ∈ K := ⟨hq.1,le_rfl,hvTop⟩
  have htrace : ∀ t ∈ Icc 0 q.2, (q.1,t) ∈ K := fun t ht => ⟨hq.1,ht.1,ht.2.trans hq.2.2⟩
  have hlog := BpChainB.logGamma_primitive hs hq.2.1
    (fun t ht => hKD (htrace t ht)) (fun t ht => hr _ (htrace t ht)) (fun t ht => hrv _ (htrace t ht))
  have hi : |∫ t in (0 : ℝ)..q.2, F (q.1,t)| ≤ A*q.2 := by
    calc
      _ ≤ ∫ t in (0 : ℝ)..q.2, |F (q.1,t)| := intervalIntegral.abs_integral_le_integral_abs hq.2.1
      _ ≤ ∫ t in (0 : ℝ)..q.2, A := intervalIntegral.integral_mono_on hq.2.1
        ((hFc.abs.comp (continuous_const.prodMk continuous_id).continuousOn htrace).intervalIntegrable_of_Icc hq.2.1)
        intervalIntegrable_const (fun t ht => hFBound _ (htrace t ht))
      _ = A*q.2 := by simp [mul_comm]
  have hgp : ∀ z ∈ K, 0 < gamma z := fun z hz => div_pos (hs.2.2.2.2.2.1 _ (hKD hz)) (hrv z hz)
  have hdiff := BpChainB.lapse_difference_le_log (hgp q hq) (hgp _ hq0)
  have hmax : max (gamma q) (gamma (q.1,0)) ≤ B := max_le (hgBound q hq) (hgBound _ hq0)
  change |gamma q-gamma (q.1,0)| ≤ B*A*q.2
  calc
    _ ≤ max (gamma q) (gamma (q.1,0))*|Real.log (gamma q)-Real.log (gamma (q.1,0))| := hdiff
    _ ≤ B*(A*q.2) := mul_le_mul hmax (hlog ▸ hi) (abs_nonneg _) hB.le
    _ = _ := by ring

end CriticalCollapse.BpChainC.General
