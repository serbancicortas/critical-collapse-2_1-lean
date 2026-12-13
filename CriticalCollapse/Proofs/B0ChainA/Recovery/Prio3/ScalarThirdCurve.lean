module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.ThirdTraceWeights
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.ThirdCalculus
public import CriticalCollapse.Proofs.Ria279.C3PhiParentSix
public import CriticalCollapse.Proofs.RiiOwnerB.SmoothActualSource
public import CriticalCollapse.Proofs.RiiOwnerB.BoundarySecondAssembly
public import CriticalCollapse.Proofs.RiiOwnerB.ScalarSecondGarfDifference
public import CriticalCollapse.Proofs.RiiOwnerB.FirstScalarClosedSource

@[expose] public section

namespace CriticalCollapse.B0ChainARecovery.Prio3

open Set DoubleNull RiiOwnerB

/-- Actual matching-curve contribution to graph node
P:main-proposition-region-ii#dV3-phi (arXiv v1 L.1844): the pure third scalar
chart jet has the stated weighted curve order, with no curve-jet bound or
higher regularity hypothesis. The complete landed RI third-error export,
Garfinkle jets, source smoothness and lower scalar estimates are instantiated
internally, with the standing A universally quantified. -/
theorem scalarThird_curve_pure_bound (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) (c : ℝ) (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) :
    ∃ U > 0, ∃ T > 0, ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let P := regionIIV n c Λ uIn
      let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      ∀ p ∈ P,
        |Real.sqrt (R (uCurve c Λ (-|p.2|^(2*n)),p.2))*
          partialV P (partialV P (partialV P Φ)) (uCurve c Λ (-|p.2|^(2*n)),p.2)| ≤
            T*|p.2|^((n:ℝ)-3) := by
  obtain ⟨UC,hUC,C0,hC0,HC⟩ := riiC0B_of_centerData n hn Λ hΛ A hA
  obtain ⟨UB,hUB,B,hB,HB⟩ := dVPhiFirstDerivatives_of_centerData n hn Λ hΛ A hA
  obtain ⟨UG,hUG,HG⟩ := globalBootstrap_of_centerData n hn Λ hΛ A hA
  have hcB := Phia285.canonicalParameter_bounds hn hc
  have hcn : |c| ≤ 1 := abs_le.mpr ⟨by nlinarith [hcB.2.1],by nlinarith [hcB.2.1]⟩
  obtain ⟨E,hE,UE,hUE,HE⟩ := Ria279.mainPropositionRegionI_c2_phiEstimates c Λ hΛ hcB.1 hcB.2.1
  obtain ⟨E3,hE3,U3,hU3,HE3⟩ := Ria279.mainPropositionRegionI_c3_phiEstimates6 c Λ hΛ hcB.1 hcB.2.1
  obtain ⟨US,hUS,HS⟩ := smooth3_of_centerData n hn Λ hΛ
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hβ := SmallB151.two_sub_alphaC_mem n hn c hc
  obtain ⟨Ymax,hYmax,HYmax⟩ := regionII_monomial_bounded hn hc hΛ (a := 0) (b := 1)
    (by norm_num) (by simpa using hβ.1.le)
  let K := Riid288.curveK c Λ
  have hK : 0 < K := Riid288.curveK_pos c hΛ
  let T1 := B*(1+Ymax/Real.sqrt K)
  let S1 := 4*(n:ℝ)^2*(E*(Ymax/Real.sqrt K)+1)
  let S3 := 8*(n:ℝ)^3*(E3*(Ymax/Real.sqrt K)+1)
  let T := (2*(n:ℝ)-1)*(2*(n:ℝ)-2)*T1+3*(2*(n:ℝ)-1)*S1+S3
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,UC,UB,UG,UE,U3,US] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  have hNfac : 0 < 2*(n:ℝ)-1 := by linarith
  have hNfac2 : 0 < 2*(n:ℝ)-2 := by linarith
  refine ⟨U,hU,T,by dsimp [T,T1,S1,S3]; positivity,?_⟩
  intro uIn huIn Ω2 r φ D hSol hData hCurve P R Φ
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1,HU UC (by simp)],huIn.2⟩
  have huB : uIn ∈ Ico (-UB) 0 := ⟨by linarith [huIn.1,HU UB (by simp)],huIn.2⟩
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1,HU UG (by simp)],huIn.2⟩
  have huE : uIn ∈ Ico (-UE) 0 := ⟨by linarith [huIn.1,HU UE (by simp)],huIn.2⟩
  have hu1 : uIn ∈ Ico (-1:ℝ) 0 := ⟨by linarith [huIn.1,HU 1 (by simp)],huIn.2⟩
  have hu3 : uIn ∈ Ico (-U3) 0 := ⟨by linarith [huIn.1,HU U3 (by simp)],huIn.2⟩
  have huS : uIn ∈ Ico (-US) 0 := ⟨by linarith [huIn.1,HU US (by simp)],huIn.2⟩
  have hSol3 := HS c hc uIn huS Ω2 r φ hSol hData
  have H0 := HC c hc uIn huC Ω2 r φ hSol hData hCurve
  have Hφ := HB c hc uIn huB Ω2 r φ hSol hData hCurve
  obtain ⟨hRI,hRIData,hRII,hcurve,_⟩ := HG c hc uIn huG Ω2 r φ hSol hData hCurve
  have hchart := regionII_source_chart_solution (by omega : 1 ≤ n) 2 hRII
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
  have hRI0 : regionI c Λ uIn ⊆ GarfExact.D0 := fun q hq =>
    ⟨hq.2.2.1,hq.2.2.2.trans_lt (Riixi300.xi_vCurve_neg_of_neg hcB.2.2 hΛ hq.2.1)⟩
  intro p hp
  let a := uCurve c Λ (-|p.2|^(2*n))
  let pc : ℝ × ℝ := (a,p.2)
  let raw := Eiib299.chartW n pc
  have hs := regionIIV_horizontal hn hc hΛ hp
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
  have hcurveP := matching_curve_power hn hc hΛ hp
  have hcanon : 2*(n:ℝ)*c^2 = 2*(n:ℝ)-1 := by rw [hc]; field_simp
  have hvabs : |raw.2| = |p.2|^(2*(n:ℝ)) := by
    dsimp [raw,Eiib299.chartW,pc]
    rw [abs_neg,abs_of_nonneg (pow_nonneg (abs_nonneg p.2) _),
      show 2*(n:ℝ) = ((2*n:ℕ):ℝ) by push_cast; rfl,Real.rpow_natCast]
  have HErr := (HE uIn huE Ω2 r φ hRI hRIData raw hrawRI).2.2.1
  rw [scalarSecond_garf_difference hRI.2.1 hRI0 hRI.2.2.2.2.1 c hrawRI] at HErr
  have HGar := (GarfEight.garfEight_sourceBounds c hcn hraw0).2.2.2.1
  rw [(GarfExact.garfExact_second c hraw0).2.1] at HGar
  have Hraw : |partialV D (partialV D φ) raw| ≤
      E*(R pc)*|a|^(c^2)*(|p.2|^(2*(n:ℝ)))^(-c^2-1)+
        |a|^(-(1/2):ℝ)*(|p.2|^(2*(n:ℝ)))^(-(3/2):ℝ) := by
    rw [← outgoing_second_subset hSol.2.1 hRI.2.1 hRID hSol.2.2.2.2.1 hrawRI]
    have H := (abs_add_le (partialV (regionI c Λ uIn) (partialV (regionI c Λ uIn) φ) raw-
      GarfExact.phiVV c raw) (GarfExact.phiVV c raw)).trans (add_le_add HErr HGar)
    simp only [sub_add_cancel] at H
    rw [hvabs] at H
    simpa only [show raw.1 = a from rfl, show r raw = R pc from rfl, neg_div] using H
  have hr := H0.1 pc hpc
  have hvpos : 0 < partialV P R pc :=
    (by positivity : 0 < C0⁻¹*(|a|^(c^2+2)+|p.2|^(2*(n:ℝ)-1))).trans_le hr.2.2.1.1
  have hrv : |partialV P R pc| ≤ C0*(|a|^(c^2+2)+|p.2|^(2*(n:ℝ)-1)) := by
    rw [abs_of_pos hvpos]
    exact hr.2.2.1.2
  have hfac := boundarySecond_first_factors hy hm hm1 hK (sq_nonneg c) (by linarith : (1:ℝ) ≤ n)
    hymax hC0.le hB.le hcurveP hr.1.1 hr.1.2.1 hrv (Hφ.2.1 pc hpc).1
  have hrawBound := boundarySecond_raw_majorant hy hm hm1 hK (sq_nonneg c)
    (by positivity : (0:ℝ) < n) hcanon hymax hcurveP hr.1.2.1 hE.le Hraw
  have hRI3 : ContDiffOn ℝ 3 φ (regionI c Λ uIn) := hSol3.2.2.2.2.1.mono hRID
  have HErr3 := (HE3 uIn hu3 Ω2 r φ hRI hRIData raw hrawRI).2
  rw [scalarThird_garf_difference hRI.2.1 hRI0 hRI3 c hrawRI] at HErr3
  have HGar3 := (GarfEight.garfEight_sourceBounds c hcn hraw0).2.2.2.2.2.1
  rw [(GarfExact.garfExact_scalar_jets c hraw0).2.2.2.2] at HGar3
  have Hraw3 : |partialV D (partialV D (partialV D φ)) raw| ≤
      E3*|a|^(c^2+1)*(|p.2|^(2*(n:ℝ)))^(-c^2-2)+
        |a|^(-(1/2):ℝ)*(|p.2|^(2*(n:ℝ)))^(-(5/2):ℝ) := by
    rw [← outgoing_third_subset hSol.2.1 hRI.2.1 hRID hSol3.2.2.2.2.1 hrawRI]
    have H := (abs_add_le
      (partialV (regionI c Λ uIn) (partialV (regionI c Λ uIn) (partialV (regionI c Λ uIn) φ)) raw-
        GarfExact.phiVVV c raw) (GarfExact.phiVVV c raw)).trans (add_le_add HErr3 HGar3)
    simp only [sub_add_cancel] at H
    rw [hvabs] at H
    simpa only [show raw.1 = a from rfl,neg_div] using H
  have hrawBound3 := scalarThird_raw_majorant hy hm hm1 hK (sq_nonneg c)
    (by positivity : (0:ℝ) < n) hcanon hymax hcurveP hr.1.2.1 hE3.le Hraw3
  have hncast : ((2*n-1:ℕ):ℝ) = 2*(n:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*n)]; push_cast; rfl
  have hfirst : partialV P Φ pc = (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*partialV D φ raw := by
    have H := (chart_partials hchart.2.1 (fun q hq => (hneg q hq).2) hQD
      (hSol.2.2.2.2.1.differentiableOn (by norm_num)) hpc).2
    simpa only [← hncast,Real.rpow_natCast] using H
  have hthird := RiiOwnerC.chart_partialV_third (by omega : 2 ≤ n) hSol.2.1 hchart.2.1
    (fun q hq => (hneg q hq).2) hQD hSol3.2.2.2.2.1 hpc
  have hcast (k j : ℕ) (hj : j ≤ k*n) :
      |p.2|^(k*n-j) = |p.2|^((k:ℝ)*n-j) := by
    rw [← Real.rpow_natCast]
    congr 1
    rw [Nat.cast_sub hj]
    push_cast
    rfl
  simp only [show pc.2 = p.2 from rfl,hcast 2 3 (by omega),hcast 4 3 (by omega),
    hcast 6 3 (by omega)] at hthird
  have hpow1 : |p.2|^(2*(n:ℝ)-1)/|p.2|^2 = |p.2|^(2*(n:ℝ)-3) := by
    rw [← Real.rpow_two,← Real.rpow_sub hy]; congr 1; ring
  have hpow2 : (|p.2|^(2*(n:ℝ)-1))^2/|p.2| = |p.2|^(4*(n:ℝ)-3) := by
    rw [← Real.rpow_natCast (|p.2|^(2*(n:ℝ)-1)) 2,← Real.rpow_mul hy.le]
    conv_lhs => rhs; rw [← Real.rpow_one |p.2|]
    rw [← Real.rpow_sub hy]; congr 1; ring
  have hpow3 : (|p.2|^(2*(n:ℝ)-1))^3 = |p.2|^(6*(n:ℝ)-3) := by
    rw [← Real.rpow_natCast (|p.2|^(2*(n:ℝ)-1)) 3,← Real.rpow_mul hy.le]
    congr 1; ring
  have hthird' : partialV P (partialV P (partialV P Φ)) pc =
      ((2*(n:ℝ)-1)*(2*(n:ℝ)-2)/|p.2|^2)*partialV P Φ pc-
      (3*(2*(n:ℝ)-1)/|p.2|)*(2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))^2*
        partialV D (partialV D φ) raw+
      (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))^3*partialV D (partialV D (partialV D φ)) raw := by
    rw [hthird,hfirst]
    have he1 : ((2*(n:ℝ)-1)*(2*(n:ℝ)-2)/|p.2|^2)*
        ((2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*partialV D φ raw) =
        (2*(n:ℝ))*(2*(n:ℝ)-1)*(2*(n:ℝ)-2)*|p.2|^(2*(n:ℝ)-3)*partialV D φ raw := by
      rw [← hpow1]; ring
    have he2 : (3*(2*(n:ℝ)-1)/|p.2|)*(2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))^2 =
        3*(2*(n:ℝ))^2*(2*(n:ℝ)-1)*|p.2|^(4*(n:ℝ)-3) := by
      rw [mul_pow,← hpow2]; ring
    rw [he1,he2]
    simp only [mul_pow,hpow3,Nat.cast_ofNat]
    rfl
  exact scalarThird_chart_assembly hy (by linarith : (2:ℝ) ≤ n)
    (by dsimp [T1]; positivity) (by dsimp [S1]; positivity) (by dsimp [S3]; positivity)
    hfac.1 hrawBound hrawBound3 hthird'

end CriticalCollapse.B0ChainARecovery.Prio3
