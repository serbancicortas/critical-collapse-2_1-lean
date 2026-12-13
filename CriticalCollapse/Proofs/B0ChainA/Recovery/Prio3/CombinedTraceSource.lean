module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedTraceWeights
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedTraceCalculus
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.ScalarThirdCurve
public import CriticalCollapse.Proofs.Ria279.C3LapseParentFive
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio2.RenormalizedJet

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3
open Set DoubleNull RiiOwnerB

/-- Matching-curve error in graph node
P:main-proposition-region-ii#dV3-lapse-cancellation (arXiv v1 L.1866--1810).
The actual combined lapse/scalar trace is O(|V|^(n-2)), derived from ALL
three Region I error jets and exact Garfinkle cancellation. No trace or
higher regularity premise is assumed. -/
theorem lapseThird_combined_trace_fixedC (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) (c : ℝ) (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) :
    ∃ U > 0, ∃ T > 0, ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let P := regionIIV n c Λ uIn
      let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω2 (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      ∀ p ∈ P,
        |(partialV P)^[3] (fun q => Real.log (O q)+2*c*Φ q)
          (uCurve c Λ (-|p.2|^(2*n)),p.2)| ≤ T*|p.2|^((n:ℝ)-2) := by
  have hcB := Phia285.canonicalParameter_bounds hn hc
  have hcn : |c| ≤ 1 := abs_le.mpr ⟨by nlinarith [hcB.2.1],by nlinarith [hcB.2.1]⟩
  obtain ⟨UC,hUC,C0,hC0,HC⟩ := riiC0B_of_centerData n hn Λ hΛ A hA
  obtain ⟨UG,hUG,HG⟩ := globalBootstrap_of_centerData n hn Λ hΛ A hA
  obtain ⟨US,hUS,HS⟩ := smooth3_of_centerData n hn Λ hΛ
  obtain ⟨L1,hL1,UL1,hUL1,HL1⟩ := Ria279.mainPropositionRegionI_c1_lapseAndREstimates c Λ hΛ hcB.1 hcB.2.1
  obtain ⟨L2,hL2,UL2,hUL2,HL2⟩ := Ria279.mainPropositionRegionI_c2_lapseEstimates5 c Λ hΛ hcB.1 hcB.2.1
  obtain ⟨L3,hL3,UL3,hUL3,HL3⟩ := Ria279.mainPropositionRegionI_c3_lapseEstimates5 c Λ hΛ hcB.1 hcB.2.1
  obtain ⟨P1,hP1,UP1,hUP1,HP1⟩ := Ria279.mainPropositionRegionI_c1_phiEstimates c Λ hΛ hcB.1 hcB.2.1
  obtain ⟨P2,hP2,UP2,hUP2,HP2⟩ := Ria279.mainPropositionRegionI_c2_phiEstimates c Λ hΛ hcB.1 hcB.2.1
  obtain ⟨P3,hP3,UP3,hUP3,HP3⟩ := Ria279.mainPropositionRegionI_c3_phiEstimates6 c Λ hΛ hcB.1 hcB.2.1
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hβ := SmallB151.two_sub_alphaC_mem n hn c hc
  obtain ⟨Ymax,hYmax,HYmax⟩ := regionII_monomial_bounded hn hc hΛ (a := 0) (b := 1)
    (by norm_num) (by simpa using hβ.1.le)
  let K := Riid288.curveK c Λ
  have hK : 0 < K := Riid288.curveK_pos c hΛ
  obtain ⟨k,hk,Hk⟩ := SmallB151.VC_eq_neg n (by omega : 1 ≤ n) c hc Λ hΛ
  let T := (2*(n:ℝ))*(2*(n:ℝ)-1)*(2*(n:ℝ)-2)*(L1/k+
      2*P1*((Real.sqrt K)⁻¹+Ymax^((n:ℝ)-1)))+
      3*(2*(n:ℝ))^2*(2*(n:ℝ)-1)*((L2+2*P2)*(Real.sqrt K)⁻¹+(|Λ|/2)*Ymax^(3*(n:ℝ)-1))+
      (2*(n:ℝ))^3*(L3+2*P3)*(Real.sqrt K)⁻¹
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,UC,UG,US,UL1,UL2,UL3,UP1,UP2,UP3] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  have hNN1 : 0 < 2*(n:ℝ)-1 := by linarith
  have hNN2 : 0 < 2*(n:ℝ)-2 := by linarith
  refine ⟨U,hU,T,by dsimp [T]; positivity,?_⟩
  intro uIn huIn Ω2 r φ D hSol hData hCurve P O Φ
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1,HU UC (by simp)],huIn.2⟩
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1,HU UG (by simp)],huIn.2⟩
  have huS : uIn ∈ Ico (-US) 0 := ⟨by linarith [huIn.1,HU US (by simp)],huIn.2⟩
  have hu1 : uIn ∈ Ico (-1:ℝ) 0 := ⟨by linarith [huIn.1,HU 1 (by simp)],huIn.2⟩
  have huL1 : uIn ∈ Ico (-UL1) 0 := ⟨by linarith [huIn.1,HU UL1 (by simp)],huIn.2⟩
  have huL2 : uIn ∈ Ico (-UL2) 0 := ⟨by linarith [huIn.1,HU UL2 (by simp)],huIn.2⟩
  have huL3 : uIn ∈ Ico (-UL3) 0 := ⟨by linarith [huIn.1,HU UL3 (by simp)],huIn.2⟩
  have huP1 : uIn ∈ Ico (-UP1) 0 := ⟨by linarith [huIn.1,HU UP1 (by simp)],huIn.2⟩
  have huP2 : uIn ∈ Ico (-UP2) 0 := ⟨by linarith [huIn.1,HU UP2 (by simp)],huIn.2⟩
  have huP3 : uIn ∈ Ico (-UP3) 0 := ⟨by linarith [huIn.1,HU UP3 (by simp)],huIn.2⟩
  have hSol3 := HS c hc uIn huS Ω2 r φ hSol hData
  have H0 := HC c hc uIn huC Ω2 r φ hSol hData hCurve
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
  let f := fun q => Real.log (Ω2 q)-Real.log (garfinkleOmega2 c q)
  let g := fun q => φ q-garfinklePhi c q
  let E := fun q => f q+2*c*g q
  have hD0 : D ⊆ GarfExact.D0 := fun q hq => ⟨hq.2.1,hq.2.2⟩
  have hGar := GarfExact.garfExact_solution c 3 (by norm_num)
  have hGl : ContDiffOn ℝ 3 (fun q => Real.log (garfinkleOmega2 c q)) D := by
    apply ((hGar.2.2.1.log (fun q hq => (hGar.2.2.2.2.2.1 q hq).ne')).mono hD0).congr
    intro q hq
    rw [GarfProv.lapse_eq c (hD0 hq)]
  have hGp : ContDiffOn ℝ 3 (garfinklePhi c) D := by
    apply (hGar.2.2.2.2.1.mono hD0).congr
    intro q hq
    exact GarfProv.phi_eq c (hD0 hq)
  have hlog := hSol3.2.2.1.log (fun q hq => (hSol.2.2.2.2.2.1 q hq).ne')
  have hf : ContDiffOn ℝ 3 f D := hlog.sub hGl
  have hg : ContDiffOn ℝ 3 g D := hSol3.2.2.2.2.1.sub hGp
  have hE : ContDiffOn ℝ 3 E D := hf.add (contDiffOn_const.mul hg)
  have hlin (j : ℕ) (hj : j ≤ 3) := outgoingJet_linear hRI.2.1
    ((hf.mono hRID).of_le (by exact_mod_cast hj))
    ((hg.mono hRID).of_le (by exact_mod_cast hj)) (2*c) hrawRI
  have hrestrict1 : partialV D E raw=partialV (regionI c Λ uIn) E raw := by
    exact (Model2.partialV_subset hRID hRI.2.1 hrawRI
      (hE.differentiableOn (by norm_num) raw (hRID hrawRI))).symm
  have hrestrict2 : partialV D (partialV D E) raw=
      partialV (regionI c Λ uIn) (partialV (regionI c Λ uIn) E) raw :=
    (outgoing_second_subset hSol.2.1 hRI.2.1 hRID (hE.of_le (by norm_num)) hrawRI).symm
  have hrestrict3 : partialV D (partialV D (partialV D E)) raw=
      partialV (regionI c Λ uIn) (partialV (regionI c Λ uIn) (partialV (regionI c Λ uIn) E)) raw :=
    (outgoing_third_subset hSol.2.1 hRI.2.1 hRID hE hrawRI).symm
  have linbound {x y L P : ℝ} (hL : |x| ≤ L) (hP : |y| ≤ P) : |x+2*c*y| ≤ L+2*P := by
    have H := abs_add_le x (2*c*y)
    have HH := mul_le_mul (show |2*c| ≤ 2 by rw [abs_mul]; norm_num; nlinarith only [hcn]) hP (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
    rw [abs_mul] at H
    linarith only [H,HH,hL]
  let δ := 1+alphaC c/(2*c^2)-alphaC c
  have Hf1 : |partialV D E raw| ≤ L1*|a|^(δ+1/2)*(|p.2|^(2*(n:ℝ)))^(-1/2:ℝ)+
      2*P1*(|a|^(c^2+1)*(|p.2|^(2*(n:ℝ)))^(-c^2)+|a|^δ) := by
    rw [hrestrict1]
    have HL := (HL1 uIn huL1 Ω2 r φ hRI hRIData raw hrawRI).1
    have HP := (HP1 uIn huP1 Ω2 r φ hRI hRIData raw hrawRI).2.2.2.2
    rw [hvabs] at HL HP
    have H := linbound HL HP
    have HE := hlin 1 (by norm_num)
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at HE
    rw [HE]
    simpa only [show raw.1=a from rfl,δ,neg_div,mul_add,mul_assoc] using H
  have Hf2 : |partialV D (partialV D E) raw| ≤
      (L2+2*P2)*|a|^(c^2+1)*(|p.2|^(2*(n:ℝ)))^(-c^2-1)+|Λ|/2 := by
    rw [hrestrict2]
    have HL := (HL2 uIn huL2 Ω2 r φ hRI hRIData raw hrawRI).2.2.1
    have HP := (HP2 uIn huP2 Ω2 r φ hRI hRIData raw hrawRI).2.2.1
    have hlf := RrChainB.mixedJet_sub_constMul hRI.2.1 2
      ((hlog.mono hRID).of_le (by norm_num)) ((hGl.mono hRID).of_le (by norm_num))
      1 0 2 (by norm_num) raw hrawRI
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,one_mul] at hlf
    have HL' : |partialV (regionI c Λ uIn) (partialV (regionI c Λ uIn) f) raw| ≤
        L2*|a|^(c^2+1)*(|p.2|^(2*(n:ℝ)))^(-c^2-1)+|Λ|/2 := by
      rw [hlf]
      have H := (abs_sub (_+Λ/2) (Λ/2)).trans (add_le_add HL le_rfl)
      simp only [add_sub_cancel_right,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at H
      rw [hvabs,Real.div_rpow (abs_nonneg _) (by positivity),div_eq_mul_inv,
        ← Real.rpow_neg (by positivity)] at H
      simpa only [show raw.1=a from rfl,show -(c^2+1) = -c^2-1 by ring,mul_assoc] using H
    have HP' : |partialV (regionI c Λ uIn) (partialV (regionI c Λ uIn) g) raw| ≤
        P2*|a|^(c^2+1)*(|p.2|^(2*(n:ℝ)))^(-c^2-1) := by
      have hr := (H0.1 pc hpc).1.2.1
      change r raw ≤ |a| at hr
      rw [hvabs] at HP
      simp only [show raw.1=a from rfl] at HP
      apply HP.trans
      calc
        _ ≤ P2*|a| *|a|^(c^2)*(|p.2|^(2*(n:ℝ)))^(-c^2-1) := by gcongr
        _ = _ := by rw [show c^2+1=1+c^2 by ring,Real.rpow_add hm,Real.rpow_one]; ring
    have H := linbound HL' HP'
    have HE := hlin 2 (by norm_num)
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at HE
    rw [HE]
    convert H using 1 <;> ring
  have Hf3 : |partialV D (partialV D (partialV D E)) raw| ≤
      (L3+2*P3)*|a|^(c^2+1)*(|p.2|^(2*(n:ℝ)))^(-c^2-2) := by
    rw [hrestrict3]
    have HL := (HL3 uIn huL3 Ω2 r φ hRI hRIData raw hrawRI).2.2
    have HP := (HP3 uIn huP3 Ω2 r φ hRI hRIData raw hrawRI).2
    have hlf := RrChainB.mixedJet_sub_constMul hRI.2.1 3 (hlog.mono hRID) (hGl.mono hRID)
      1 0 3 (by norm_num) raw hrawRI
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,one_mul] at hlf
    rw [← hlf,hvabs] at HL
    rw [hvabs] at HP
    simp only [show raw.1=a from rfl] at HL HP
    have H := linbound HL HP
    have HE := hlin 3 le_rfl
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at HE
    rw [HE]
    convert H using 1 <;> ring
  have hjet := combinedTrace_jet (by omega : 1 ≤ n) hc hSol.2.1 hchart.2.1 hD0
    hneg hQD hSol3.2.2.1 hSol3.2.2.2.2.1 hSol.2.2.2.2.2.1 hpc
  rw [hjet]
  have hchart3 := RiiOwnerC.chart_partialV_third (by omega : 2 ≤ n) hSol.2.1 hchart.2.1
    (fun q hq => (hneg q hq).2) hQD hE hpc
  have hcast2 : |p.2|^(2*n-3)=|p.2|^(2*(n:ℝ)-3) := by
    rw [← Real.rpow_natCast,Nat.cast_sub (by omega : 3 ≤ 2*n)]; push_cast; rfl
  have hcast4 : |p.2|^(4*n-3)=|p.2|^(4*(n:ℝ)-3) := by
    rw [← Real.rpow_natCast,Nat.cast_sub (by omega : 3 ≤ 4*n)]; push_cast; rfl
  have hcast6 : |p.2|^(6*n-3)=|p.2|^(6*(n:ℝ)-3) := by
    rw [← Real.rpow_natCast,Nat.cast_sub (by omega : 3 ≤ 6*n)]; push_cast; rfl
  simp only [show pc.2=p.2 from rfl,hcast2,hcast4,hcast6] at hchart3
  have hcurveβ : |p.2|=k*|a|^(2-alphaC c) := by
    have hca := SmallB151.VC_uC n (by omega : 1 ≤ n) (pow_ne_zero 2 hcB.2.2) hΛ.ne (hneg p hp).2.le
    have H := Hk a
    change coordV n (vCurve c Λ a)=p.2 at hca
    rw [hca] at H
    rw [abs_of_neg (hneg p hp).2]
    linarith only [H]
  have hδ : 0 ≤ δ := (Ria279.improveA1_exponent hcB.1 hcB.2.1).2.1.le
  have hδβ : 2-alphaC c ≤ δ+1/2 := by
    have he : δ+1/2-(2-alphaC c)=c^2/2 := by
      dsimp [δ,alphaC]
      field_simp [hcB.2.2]
      ring
    linarith only [he,sq_nonneg c]
  have HH := combinedTrace_chart_bound hy hm hm1 hK hk (sq_nonneg c)
    (by linarith : (2:ℝ) ≤ n) hδ hδβ hcanon hymax hcurveP hcurveβ
    hL1.le hL2.le hL3.le hP1.le hP2.le hP3.le (by positivity : 0 ≤ |Λ|/2)
    Hf1 Hf2 Hf3 hchart3
  simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply,T,E,f,g] using HH

end CriticalCollapse.B0ChainARecovery.Prio3
