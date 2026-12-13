module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio2.RenormalizedJet
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio2.LapseTraceAlgebra
public import CriticalCollapse.Proofs.RiiOwnerB.SourceChartSolution
public import CriticalCollapse.Proofs.RiiOwnerB.SourceMajorants
public import CriticalCollapse.Proofs.RiiOwnerB.GlobalBootstrapData
public import CriticalCollapse.Proofs.RiiOwnerB.OutgoingLapseChart

@[expose] public section

namespace CriticalCollapse.B0ChainARecovery.Prio2

open Set DoubleNull GarfExact

/-- Graph node P:main-proposition-region-ii#lapse-second-derivatives
(arXiv v1 L.1814--1759): prove the actual matching trace estimate from the
landed Region I first/second logarithmic lapse bounds and exact Garfinkle
jets. No boundary estimate or higher regularity is assumed. -/
theorem lapseSecond_trace_fixedC (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) (c : ℝ) (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) :
    ∃ U > 0, ∃ T > 0, ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let P := regionIIV n c Λ uIn
      let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω2 (Eiib299.chartW n p)
      ∀ p ∈ P,
        |partialV P (partialV P (fun q => Real.log (O q)))
          (uCurve c Λ (-|p.2|^(2*n)),p.2)| ≤
        T*|p.2|^((n:ℝ)-2)*|uCurve c Λ (-|p.2|^(2*n))|^(-1/2:ℝ) := by
  have hcB := Phia285.canonicalParameter_bounds hn hc
  have hcn : |c| ≤ 1 := abs_le.mpr ⟨by nlinarith [hcB.2.1],by nlinarith [hcB.2.1]⟩
  obtain ⟨UG,hUG,HG⟩ := RiiOwnerB.globalBootstrap_of_centerData n hn Λ hΛ A hA
  obtain ⟨UT,hUT,T,hT,HT⟩ := RiiOwnerB.outgoing_lapse_trace_bound hn c Λ hc hΛ
  obtain ⟨E,hE,UE,hUE,HE⟩ := Ria279.mainPropositionRegionI_c2_lapseEstimates5 c Λ hΛ hcB.1 hcB.2.1
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hβ := SmallB151.two_sub_alphaC_mem n hn c hc
  obtain ⟨Ymax,hYmax,HYmax⟩ := RiiOwnerB.regionII_monomial_bounded hn hc hΛ
    (a := 0) (b := 1) (by norm_num) (by simpa using hβ.1.le)
  let K := Riid288.curveK c Λ
  have hK : 0 < K := Riid288.curveK_pos c hΛ
  let S := 4*(n:ℝ)^2*(E*(Ymax/Real.sqrt K)+(|Λ|/2)*Ymax^(3*(n:ℝ))+2)
  let C := 2*(n:ℝ)*(2*(n:ℝ)-1)*T+S
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,UG,UT,UE] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  have hNN : 0 < 2*(n:ℝ)-1 := by linarith
  refine ⟨U,hU,C,by dsimp [C,S]; positivity,?_⟩
  intro uIn huIn Ω2 r φ D hSol hData hCurve P O
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1,HU UG (by simp)],huIn.2⟩
  have huT : uIn ∈ Ico (-UT) 0 := ⟨by linarith [huIn.1,HU UT (by simp)],huIn.2⟩
  have huE : uIn ∈ Ico (-UE) 0 := ⟨by linarith [huIn.1,HU UE (by simp)],huIn.2⟩
  have hu1 : uIn ∈ Ico (-1:ℝ) 0 := ⟨by linarith [huIn.1,HU 1 (by simp)],huIn.2⟩
  obtain ⟨hRI,hRIData,hRII,hcurve,_⟩ := HG c hc uIn huG Ω2 r φ hSol hData hCurve
  have hchart := RiiOwnerB.regionII_source_chart_solution (by omega : 1 ≤ n) 2 hRII
  have hneg (p : ℝ × ℝ) (hp : p ∈ P) : p.1 < 0 ∧ p.2 < 0 := by
    have H := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp
    exact ⟨H.2.1,H.2.2.2⟩
  have hRID : regionI c Λ uIn ⊆ D := fun q hq =>
    ⟨hq.1,hq.2.2.1,hq.2.2.2.trans_lt (Riixi300.xi_vCurve_neg_of_neg hcB.2.2 hΛ hq.2.1)⟩
  have hRIIData : regionII c Λ uIn ⊆ D := fun q hq =>
    ⟨hq.1,(hcurve q.1 ⟨hq.1,hq.2.1⟩).le.trans hq.2.2.1,hq.2.2.2⟩
  have hQR : MapsTo (Eiib299.chartW n) P (regionII c Λ uIn) := by
    rintro q ⟨z,hz,rfl⟩
    simpa only [Eiib299.chartW,SmallB151.negPow_coordV (by omega : 1 ≤ n) hz.2.2.2.le] using hz
  have hQD : MapsTo (Eiib299.chartW n) P D := fun q hq => hRIIData (hQR hq)
  have hRI0 : regionI c Λ uIn ⊆ D0 := fun q hq =>
    ⟨hq.2.2.1,hq.2.2.2.trans_lt (Riixi300.xi_vCurve_neg_of_neg hcB.2.2 hΛ hq.2.1)⟩
  let F : ℝ × ℝ → ℝ := fun q => Real.log (2*(n:ℝ)*|q.2|^(c^2)*Ω2 q)
  have hF : ContDiffOn ℝ 2 F D := renormalized_lapse_contDiff
    (fun q hq => hq.2.2) hSol.2.2.1 hSol.2.2.2.2.2.1 c (n:ℝ) (by positivity)
  have eℓ : EqOn (fun q => Real.log (O q)) (fun q => F (Eiib299.chartW n q)) P := by
    intro q hq
    dsimp [O,F,Eiib299.chartW]
    rw [(RiiOwnerB.canonical_chart_weight (by omega : 1 ≤ n) hc (hneg q hq).2).1]
  have eℓv : EqOn (partialV P (fun q => Real.log (O q)))
      (partialV P (fun q => F (Eiib299.chartW n q))) P := fun q hq => partialV_congr eℓ hq
  intro p hp
  let a := uCurve c Λ (-|p.2|^(2*n))
  let pc : ℝ × ℝ := (a,p.2)
  let raw := Eiib299.chartW n pc
  have hs := RiiOwnerB.regionIIV_horizontal hn hc hΛ hp
  have hpc : pc ∈ P := hs.2 _ ⟨hs.1,le_rfl⟩
  have hraw := hQR hpc
  have hvc : vCurve c Λ raw.1 = raw.2 := Riid288.vCurve_uCurve (v := -|p.2|^(2*n))
    (sq_pos_of_ne_zero hcB.2.2) hΛ (neg_neg_of_pos (pow_pos (abs_pos.mpr (hneg p hp).2.ne) _))
  have hrawRI : raw ∈ regionI c Λ uIn :=
    ⟨hraw.1,hraw.2.1,((hcurve _ ⟨hraw.1,hraw.2.1⟩).le.trans_eq hvc),hvc.symm.le⟩
  have hraw0 := hRI0 hrawRI
  have hy : 0 < |p.2| := abs_pos.mpr (hneg p hp).2.ne
  have hm : 0 < |a| := abs_pos.mpr (hneg pc hpc).1.ne
  have hm1 : |a| ≤ 1 := by
    have H := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn pc).1 hpc
    rw [abs_of_neg (hneg pc hpc).1]
    linarith [hu1.1,H.1]
  have hymax := HYmax uIn hu1 p (Or.inl hp)
  simp only [Real.rpow_one,Real.rpow_zero,mul_one] at hymax
  have hcurveP := RiiOwnerB.matching_curve_power hn hc hΛ hp
  have hcanon : 2*(n:ℝ)*c^2 = 2*(n:ℝ)-1 := by rw [hc]; field_simp
  have hvabs : |raw.2| = |p.2|^(2*(n:ℝ)) := by
    dsimp [raw,Eiib299.chartW,pc]
    rw [abs_neg,abs_of_nonneg (pow_nonneg (abs_nonneg p.2) _),
      show 2*(n:ℝ) = ((2*n:ℕ):ℝ) by push_cast; rfl,Real.rpow_natCast]
  have Hfirst : |partialV D F raw| ≤ T*|a|^(-1/2:ℝ)*(|p.2|^(2*(n:ℝ)))^(-1/2:ℝ) := by
    rw [← Model2.partialV_subset hRID hRI.2.1 hrawRI (hF.differentiableOn (by norm_num) raw (hRID hrawRI))]
    have H := HT uIn huT Ω2 r φ hRI hRIData raw hrawRI
    simpa only [F,hvabs,show raw.1 = a from rfl,neg_div] using H
  have Herr := (HE uIn huE Ω2 r φ hRI hRIData raw hrawRI).2.2.1
  rw [garf_log_second_on hRI.2.1 hRI0 c hrawRI] at Herr
  have Herr' : |partialV (regionI c Λ uIn)
      (partialV (regionI c Λ uIn) (fun q => Real.log (Ω2 q)-logLapse c q)) raw| ≤
      E*|a|^(c^2+1)*(|p.2|^(2*(n:ℝ)))^(-c^2-1)+|Λ|/2 := by
    rw [log_error_second hRI.2.1 hRI0 hRI.2.2.1 hRI.2.2.2.2.2.1 c hrawRI]
    have H := (abs_sub (partialV (regionI c Λ uIn)
      (partialV (regionI c Λ uIn) (fun q => Real.log (Ω2 q))) raw-logVV c raw+Λ/2) (Λ/2)).trans
      (add_le_add Herr le_rfl)
    simp only [add_sub_cancel_right,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at H
    rw [hvabs,Real.div_rpow (abs_nonneg _) (by positivity),div_eq_mul_inv,← Real.rpow_neg (by positivity)] at H
    simpa only [show raw.1 = a from rfl, show -(c^2+1) = -c^2-1 by ring, mul_assoc] using H
  have HGar := (GarfEight.garfEight_sourceBounds c hcn hraw0).2.2.2.1
  rw [(garfExact_second c hraw0).2.1,hvabs] at HGar
  change |phiVV c raw| ≤ |a|^(-1/2:ℝ)*(|p.2|^(2*(n:ℝ)))^(-3/2:ℝ) at HGar
  have Hsecond : |partialV D (partialV D F) raw| ≤
      E*|a|^(c^2+1)*(|p.2|^(2*(n:ℝ)))^(-c^2-1)+|Λ|/2+
        2*|a|^(-1/2:ℝ)*(|p.2|^(2*(n:ℝ)))^(-3/2:ℝ) := by
    rw [← RiiOwnerB.outgoing_second_subset hSol.2.1 hRI.2.1 hRID hF hrawRI,
      renormalized_lapse_second hRI.2.1 hRI0 hRI.2.2.1 hRI.2.2.2.2.2.1 c (n:ℝ) (by positivity) hrawRI]
    have H := abs_sub (partialV (regionI c Λ uIn)
      (partialV (regionI c Λ uIn) (fun q => Real.log (Ω2 q)-logLapse c q)) raw) (2*c*phiVV c raw)
    have HG := mul_le_mul_of_nonneg_left (mul_le_mul hcn HGar (abs_nonneg _) zero_le_one) (show (0:ℝ) ≤ 2 by norm_num)
    simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at H
    nlinarith only [H,Herr',HG]
  have Hraw := lapseSecond_raw_majorant hy hm hm1 hK (sq_nonneg c)
    (by positivity : (0:ℝ) < n) hcanon hymax hcurveP hE.le (by positivity : 0 ≤ |Λ|/2)
    (by norm_num : (0:ℝ) ≤ 2) Hsecond
  have Hchart : partialV P (partialV P (fun q => Real.log (O q))) pc =
      -(2*(n:ℝ)*(2*(n:ℝ)-1)*|p.2|^(2*(n:ℝ)-2))*partialV D F raw+
      (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))^2*partialV D (partialV D F) raw := by
    rw [partialV_congr eℓv hpc]
    exact RiiOwnerB.chart_outgoing_second (by omega : 1 ≤ n) hSol.2.1 hchart.2.1
      (fun q hq => (hneg q hq).2) hQD hF hpc
  exact lapseSecond_trace_assembly hy hm (by linarith : (1:ℝ) ≤ n) hT.le Hfirst Hraw Hchart

end CriticalCollapse.B0ChainARecovery.Prio2
