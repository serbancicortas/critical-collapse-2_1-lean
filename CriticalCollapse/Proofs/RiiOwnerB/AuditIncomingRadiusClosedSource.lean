module

public import CriticalCollapse.Proofs.RiiOwnerB.AuditIncomingRadiusBound
public import CriticalCollapse.Proofs.RiiOwnerB.IncomingRadiusChart
public import CriticalCollapse.Proofs.RiiOwnerB.LapseUClosedSource

@[expose] public section

namespace CriticalCollapse.RiiOwnerB.AuditFix

open Set DoubleNull

/-- Graph node P:main-proposition-region-ii#dV2-r-and-du2-r
(arXiv v1 L.1791): the actual incoming second-radius bound and joint extension.
The sharp RI trace, exact chart/restriction and differentiated source wave
transport are instantiated internally, at a fixed canonical sign. -/
theorem incomingRadius_fixedC (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) (c : ℝ) (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) :
    ∃ U > 0, ∃ B > 0, ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let P := regionIIV n c Λ uIn
      let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      (∀ p ∈ P, |partialU P (partialU P R) p| ≤ B*|p.1|) ∧
      ∃ E : ℝ × ℝ → ℝ, ContinuousOn E (P ∪ coneC0Minus uIn) ∧ EqOn E (partialU P (partialU P R)) P := by
  obtain ⟨UC,hUC,C0,hC0,HC⟩ := riiC0B_of_centerData n hn Λ hΛ A hA
  obtain ⟨UL,hUL,L,hL,HL⟩ := lapseFirstDerivativeU_of_centerData n hn Λ hΛ A hA
  obtain ⟨UG,hUG,HG⟩ := globalBootstrap_of_centerData n hn Λ hΛ A hA
  have hcB := Phia285.canonicalParameter_bounds hn hc
  obtain ⟨T,hT,UT,hUT,HT⟩ := Ria279.mainPropositionRegionI_c1_lapseAndREstimates c Λ hΛ hcB.1 hcB.2.1
  obtain ⟨K,hK,HK⟩ := SmallB151.VC_eq_neg n (by omega : 1 ≤ n) c hc Λ hΛ
  let M := C0+1
  let B := T+(|Λ|/2*C0*(L+M))*K+1
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,UC,UL,UG,UT] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U,hU,B,by dsimp [B,M]; positivity,?_⟩
  intro uIn huIn Ω2 r φ D hSol hData hCurve P R
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1,HU UC (by simp)],huIn.2⟩
  have huL : uIn ∈ Ico (-UL) 0 := ⟨by linarith [huIn.1,HU UL (by simp)],huIn.2⟩
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1,HU UG (by simp)],huIn.2⟩
  have huT : uIn ∈ Ico (-UT) 0 := ⟨by linarith [huIn.1,HU UT (by simp)],huIn.2⟩
  have hu1 : uIn ∈ Ico (-1:ℝ) 0 := ⟨by linarith [huIn.1,HU 1 (by simp)],huIn.2⟩
  have H0 := HC c hc uIn huC Ω2 r φ hSol hData hCurve
  have HLU := HL c hc uIn huL Ω2 r φ hSol hData hCurve
  obtain ⟨hRI,hRIData,hRII,hcurve,_⟩ := HG c hc uIn huG Ω2 r φ hSol hData hCurve
  have hchart := regionII_source_chart_solution (by omega : 1 ≤ n) 2 hRII
  have hneg (p : ℝ × ℝ) (hp : p ∈ P) : p.1 < 0 ∧ p.2 < 0 := by
    have H := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp
    exact ⟨H.2.1,H.2.2.2⟩
  have hX (p : ℝ × ℝ) (hp : p ∈ P) : |p.1| ≤ 1 := by
    have H := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp
    rw [abs_of_neg H.2.1]
    linarith [hu1.1,H.1]
  have hRID : regionI c Λ uIn ⊆ D := fun q hq =>
    ⟨hq.1,hq.2.2.1,hq.2.2.2.trans_lt (Riixi300.xi_vCurve_neg_of_neg hcB.2.2 hΛ hq.2.1)⟩
  have hRIIData : regionII c Λ uIn ⊆ D := fun q hq =>
    ⟨hq.1,(hcurve q.1 ⟨hq.1,hq.2.1⟩).le.trans hq.2.2.1,hq.2.2.2⟩
  have hQR : MapsTo (Eiib299.chartW n) P (regionII c Λ uIn) := by
    rintro q ⟨z,hz,rfl⟩
    simpa only [Eiib299.chartW,SmallB151.negPow_coordV (by omega : 1 ≤ n) hz.2.2.2.le] using hz
  have hQD : MapsTo (Eiib299.chartW n) P D := fun q hq => hRIIData (hQR hq)
  have htrace : ∀ p ∈ P, |partialU P (partialU P R) (p.1,coordV n (vCurve c Λ p.1))| ≤ T*|p.1| := by
    intro p hp
    let pc : ℝ × ℝ := (p.1,coordV n (vCurve c Λ p.1))
    have hs := regionIIV_vertical (by omega : 1 ≤ n) hp
    have hpc : pc ∈ P := hs.2 _ ⟨le_rfl,hs.1⟩
    have hpcRaw : Eiib299.chartW n pc = (p.1,vCurve c Λ p.1) := by
      refine Prod.ext rfl ?_
      exact SmallB151.negPow_coordV (by omega : 1 ≤ n)
        (Riixi300.xi_vCurve_neg_of_neg hcB.2.2 hΛ (hneg p hp).1).le
    have hrawRI : (p.1,vCurve c Λ p.1) ∈ regionI c Λ uIn :=
      ⟨((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp).1,(hneg p hp).1,
        (hcurve p.1 ⟨((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp).1,(hneg p hp).1⟩).le,le_rfl⟩
    rw [chart_incoming_second hSol.2.1 hchart.2.1 (fun q hq => (hneg q hq).2) hQD
      (hSol.2.2.2.1.of_le (by norm_num)) hpc,hpcRaw,
      ← incoming_second_subset hSol.2.1 hRI.2.1 hRID (hSol.2.2.2.1.of_le (by norm_num)) hrawRI]
    obtain ⟨_,_,_,_,_,_,H⟩ := HT uIn huT Ω2 r φ hRI hRIData _ hrawRI
    exact H
  exact incomingRadius_bound_and_extension hn hc hΛ hu1 hC0.le hL.le (by dsimp [M]; positivity) hK HK hchart
    (fun p hp => by rw [abs_of_pos (hchart.2.2.2.2.2.1 p hp)]; exact (H0.1 p hp).2.2.2.1.2)
    (fun p hp => by rw [abs_of_pos (H0.1 p hp).1.2.2]; exact (H0.1 p hp).1.2.1)
    (by
      intro p hp
      have H : |partialU P R p+1/2| ≤ C0*|p.1|^2 := (H0.1 p hp).2.2.2.2.1
      have H' := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 2) (abs_nonneg p.1) (hX p hp)) hC0.le
      have ht := abs_sub (partialU P R p+1/2) (1/2:ℝ)
      norm_num at ht
      dsimp [M]
      linarith) HLU.2.1 htrace

end CriticalCollapse.RiiOwnerB.AuditFix
