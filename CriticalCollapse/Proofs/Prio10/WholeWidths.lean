module

public import CriticalCollapse.Proofs.Prio10.WholeSlopes
public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.Rrx294.CoordinateIntegral

@[expose] public section
namespace CriticalCollapse.Prio10
open Set B0 Elem Gt36 Rrx294 MiscBGB

/-- BD-V (P65-BONDI-DIFFS L.81–86) for the selected physical background at
fixed negative Lambda. The same outgoing cone starts at its actual centre,
where the quotient lapse is 2. The outgoing Raychaudhuri equation gives the
renormalized width bound with coefficient 1. -/
theorem bd_whole_seam_widths {n : ℕ} (hn : 4 ≤ n) {Lambda : ℝ} (hLambda : Lambda < 0) :
    ∃ K ≥ (1 : ℝ), ∀ uIn ∈ Ico (-bgSourceCutoff hn hLambda) 0,
    ∀ {O r phi : ℝ × ℝ → ℝ},
    let D := b0P n uIn 0
    IsDoubleNullSolution 3 Lambda D O r phi →
    EqOn O (bgCommonLapse hn hLambda uIn) (toUV n '' b0D uIn) →
    EqOn r (bgCommonRadius hn hLambda uIn) (toUV n '' b0D uIn) →
    (∀ p ∈ D, 0 < partialV D r p) →
    ∀ eps : ℝ, 0 < eps → eps ≤ 1/16 → uIn ≤ uEps eps →
    let t := uEps eps
    let V := epsilonVSeam n (b0c n) Lambda eps
    let w := tildeV eps (b0c n ^ 2) |t| (fun x => bondiGamma D O r (t,x))
    b0VGamma n t ≤ V → V ≤ 0 →
    |V| ≤ K * |t| ^ (1 / (n : ℝ)) ∧
    |V| ^ n ≤ 2 * K ^ n * |t| ^ ((b0c n ^ 2 + 2) / 2) ∧
    |V| ^ (2*n) ≤ 4 * K ^ (2*n) * |t| ^ (b0c n ^ 2 + 2) ∧
    |w V| ≤ |V| := by
  obtain ⟨K,hK,HK⟩ := secondStrip_source_seam_widths hn hLambda
  refine ⟨K,hK,?_⟩
  intro uIn huIn O r phi D hSol hO hr hJ eps he he16 hIn t V w hCentV hV
  have ht0 := uEps_neg he
  have ht1 : |t| ≤ 1 := (BdFam.cutoff_bounds he).2.le
  let L := b0VGamma n t
  have hL : L < 0 := b0Vchart_neg ht0
  let S := toUV n '' b0D uIn
  have hS : S ⊆ D := by
    change toUV n '' b0D uIn ⊆ b0P n uIn 0
    rw [toUV_image_b0D (by omega : 1 ≤ n)]
    exact fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.le⟩
  have hSlice (x : ℝ) (hx : x ∈ Icc L 0) : (t,x) ∈ D :=
    ⟨hIn,ht0,hx.1,hx.2⟩
  have hp : (t,t) ∈ b0D uIn := ⟨hIn,le_rfl,ht0⟩
  have hpS : (t,L) ∈ S := ⟨(t,t),hp,rfl⟩
  have hAtL : r (t,L) = 0 ∧ bondiGamma D O r (t,L) = 2 := by
    have hSrc := bgSource_solution hn hLambda uIn huIn
    have hCD := hSrc.2.1
    have hZ := (hCD.1 _ hp).2.mpr rfl
    have hC := hCD.2 _ hp rfl
    have hNeg := bgSource_common_chart_solution hn hLambda uIn huIn 3 (by norm_num)
    have hRv := (Model2.partialV_subset hS hNeg.2.1 hpS
      (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hS hpS))).symm.trans
      (Calc.partialV_congr hr hpS)
    have hPull := bgCommon_pullback_partials hn hLambda uIn huIn
      ((hSrc.1 3 (by norm_num)).2.2.2.1.of_le (by norm_num)) (t,t) hp
    have hRv' : partialV D r (t,L) =
        (2*(n:ℝ)*|L|^(2*(n:ℝ)-1)) * (1/2) := hRv.trans (hPull.2.trans (congrArg
          (fun x => (2*(n:ℝ)*|L|^(2*(n:ℝ)-1)) * x) hC.1))
    have hLeft := (background_power_chart 2 hn).leftInvOn ht0
    change b0vOfV n L = t at hLeft
    have hr0 : r (t,L) = 0 := by
      rw [hr hpS]
      change bgSourceRadius hn hLambda uIn (t,b0vOfV n L) = 0
      rwa [hLeft]
    refine ⟨hr0,?_⟩
    change O (t,L) / partialV D r (t,L) = 2
    rw [hO hpS,bgCommon_lapse_eq hn hLambda uIn (t,L) hL,hRv']
    change (2*(n:ℝ)*|L|^(2*(n:ℝ)-1) *
      bgSourceLapse hn hLambda uIn (t,b0vOfV n L)) /
        (2*(n:ℝ)*|L|^(2*(n:ℝ)-1)*(1/2)) = 2
    rw [hLeft,hC.2.2.2.2.1]
    have hFactor : 0 < 2*(n:ℝ)*|L|^(2*(n:ℝ)-1) := by
      have hnR : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
      have := abs_pos.mpr hL.ne
      positivity
    calc
      _ = (1:ℝ)/(1/2) := by
        simpa only [mul_one] using (mul_div_mul_left (1:ℝ) (1/2:ℝ) hFactor.ne')
      _ = _ := by norm_num
  have hJ' x (hx : x ∈ Icc L 0) := hJ _ (hSlice x hx)
  have hRd x (hx : x ∈ Icc L 0) := GammaCe.trace_hasDerivWithinAt hSlice
    (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hSlice x hx))
  have hRm : MonotoneOn (fun x => r (t,x)) (Icc L 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc L 0)
      (fun x hx => (hRd x hx).continuousWithinAt)
      (fun x hx => (hRd x (interior_subset hx)).mono interior_subset)
      (fun x hx => (hJ' x (interior_subset hx)).le)
  have hLg x (hx : x ∈ Icc L 0) :=
    GammaCe.solution_logGamma_derivative hSol hSlice hJ' hx
  have hLmem : L ∈ Icc L 0 := ⟨le_rfl,hL.le⟩
  have hGm : MonotoneOn (fun x => Real.log (bondiGamma D O r (t,x))) (Icc L 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc L 0)
      (fun x hx => (hLg x hx).continuousWithinAt)
      (fun x hx => (hLg x (interior_subset hx)).mono interior_subset)
    intro x hx
    have hx' := interior_subset hx
    have hr0 : 0 ≤ r (t,x) := hAtL.1 ▸ hRm hLmem hx' hx'.1
    exact div_nonneg (mul_nonneg hr0 (sq_nonneg _)) (hJ' x hx').le
  have hpos x (hx : x ∈ Icc L 0) : 0 < bondiGamma D O r (t,x) :=
    div_pos (hSol.2.2.2.2.2.1 _ (hSlice x hx)) (hJ' x hx)
  have hG2 x (hx : x ∈ Icc L 0) : 2 ≤ bondiGamma D O r (t,x) := by
    have hlog := hGm hLmem hx hx.1
    change Real.log (bondiGamma D O r (t,L)) ≤ _ at hlog
    rw [hAtL.2] at hlog
    exact (Real.log_le_log_iff (by norm_num : (0:ℝ) < 2) (hpos x hx)).mp hlog
  have hc0 (x : ℝ) (hx : x ∈ Icc V 0) : 0 < 2 * |t|^(b0c n ^ 2) / bondiGamma D O r (t,x) := by
    have := abs_pos.mpr ht0.ne
    exact div_pos (by positivity) (hpos x ⟨hCentV.trans hx.1,hx.2⟩)
  have hGcont : ContinuousOn (bondiGamma D O r) D :=
    (hSol.2.2.1.div (Calc.contDiffOn_partialV hSol.2.1 hSol.2.2.2.1)
      (fun p hp => (hJ p hp).ne')).continuousOn
  have hF : ContinuousOn (fun x => (2 * |t|^(b0c n ^ 2) / bondiGamma D O r (t,x)) ^
      (eps*(2-eps))) (Icc V 0) :=
    (continuousOn_const.div (hGcont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => hSlice x ⟨hCentV.trans hx.1,hx.2⟩))
      (fun x hx => (hpos x ⟨hCentV.trans hx.1,hx.2⟩).ne')).rpow_const
        (fun x hx => Or.inl (hc0 x hx).ne')
  have hWidth := rrP_tildeV_comparability (κ1 := 0) (κ2 := 1)
    (VEnd := V) le_rfl hV (by norm_num) hF (fun x hx => by
      refine ⟨Real.rpow_nonneg (hc0 x hx).le _,Real.rpow_le_one (hc0 x hx).le ?_ ?_⟩
      · apply (div_le_one (hpos x ⟨hCentV.trans hx.1,hx.2⟩)).2
        have hT := Real.rpow_le_one (abs_nonneg t) ht1 (sq_nonneg (b0c n))
        linarith only [hT,hG2 x ⟨hCentV.trans hx.1,hx.2⟩]
      · exact mul_nonneg he.le (by linarith only [he16]))
  have hWidths := HK (b0c n) eps (b0Par_c_sq n hn) he he16
  rw [← b0Par_c_sq n hn] at hWidths
  exact ⟨hWidths.1,hWidths.2.1,hWidths.2.2,by simpa only [one_mul] using hWidth.2⟩

end CriticalCollapse.Prio10
