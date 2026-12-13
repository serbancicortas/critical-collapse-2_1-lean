module

public import CriticalCollapse.Proofs.RiiOwnerB.DvPhiClosedSource
public import CriticalCollapse.Proofs.RiiOwnerB.IncomingLapseTrace
public import CriticalCollapse.Proofs.RiiOwnerB.LapseChart
public import CriticalCollapse.Proofs.RiiOwnerB.LapseUExtension
public import CriticalCollapse.Proofs.RiiOwnerB.SourceTransport

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set DoubleNull

/-- Graph node P:main-proposition-region-ii#lapse-first-derivative-u
(arXiv v1 L.1762–1768): the actual source integral formula, inverse-u estimate
and joint extension at a fixed canonical sign. The entire RI trace and all
scalar/bootstrap/curve inputs are instantiated internally. -/
theorem lapseU_fixedC (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) (c : ℝ) (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let P := regionIIV n c Λ uIn
      let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω2 (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      let ℓ : ℝ × ℝ → ℝ := fun p => Real.log (O p)
      (∀ p ∈ P, partialU P ℓ p = partialU P ℓ (p.1,coordV n (vCurve c Λ p.1)) +
        ∫ V in coordV n (vCurve c Λ p.1)..p.2,
          (Λ/2)*O (p.1,V)-partialU P Φ (p.1,V)*partialV P Φ (p.1,V)) ∧
      (∀ p ∈ P, |partialU P ℓ p| ≤ C*|p.1|^(-1:ℝ)) ∧
      ∃ L : ℝ × ℝ → ℝ, ContinuousOn L (P ∪ coneC0Minus uIn) ∧ EqOn L (partialU P ℓ) P := by
  obtain ⟨UC,hUC,C0,hC0,HC⟩ := riiC0B_of_centerData n hn Λ hΛ A hA
  obtain ⟨UD,hUD,P0,hP0,HD⟩ := riiDuphi_of_centerData n hn Λ hΛ A hA
  obtain ⟨UV,hUV,B,hB,HV⟩ := riiDvphiB_of_centerData n hn Λ hΛ A hA
  obtain ⟨UG,hUG,HG⟩ := globalBootstrap_of_centerData n hn Λ hΛ A hA
  obtain ⟨UT,hUT,T,hT,HT⟩ := incoming_lapse_trace_bound hn c Λ hc hΛ
  obtain ⟨K,hK,HK⟩ := SmallB151.VC_eq_neg n (by omega : 1 ≤ n) c hc Λ hΛ
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have heq := (Riia291.choiceDelta_parameters hn hc).1
  have hex := secondScalar_majorant_exponents (n:ℝ) hnR
  dsimp only at hex
  rw [← hc,← heq] at hex
  have he : 0 ≤ -(1/2:ℝ)+((n:ℝ)-1)*(2-alphaC c) := by nlinarith [hex.2.2.2.1]
  obtain ⟨M,hM,HM⟩ := regionII_monomial_bounded hn hc hΛ (a := -(1/2:ℝ))
    (b := (n:ℝ)-1) (by linarith) he
  let S := B*(M+1)
  let L := |Λ|/2*C0+(1+P0)*S
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,UC,UD,UV,UG,UT] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U,hU,T+L*K,by positivity,?_⟩
  intro uIn huIn Ω2 r φ D hSol hData hCurve P O Φ ℓ
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1,HU UC (by simp)],huIn.2⟩
  have huD : uIn ∈ Ico (-UD) 0 := ⟨by linarith [huIn.1,HU UD (by simp)],huIn.2⟩
  have huV : uIn ∈ Ico (-UV) 0 := ⟨by linarith [huIn.1,HU UV (by simp)],huIn.2⟩
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1,HU UG (by simp)],huIn.2⟩
  have huT : uIn ∈ Ico (-UT) 0 := ⟨by linarith [huIn.1,HU UT (by simp)],huIn.2⟩
  have hu1 : uIn ∈ Ico (-1:ℝ) 0 := ⟨by linarith [huIn.1,HU 1 (by simp)],huIn.2⟩
  have HC0 := HC c hc uIn huC Ω2 r φ hSol hData hCurve
  have HDu := HD c hc uIn huD Ω2 r φ hSol hData hCurve
  have HDv := HV c hc uIn huV Ω2 r φ hSol hData hCurve
  obtain ⟨hRI,hRIData,hRII,hcurve,_⟩ := HG c hc uIn huG Ω2 r φ hSol hData hCurve
  have hchart := regionII_source_chart_solution (by omega : 1 ≤ n) 2 hRII
  have hcB := Phia285.canonicalParameter_bounds hn hc
  have hcn : |c| ≤ 1 := abs_le.mpr ⟨by nlinarith [hcB.2.1],by nlinarith [hcB.2.1]⟩
  have hβ := SmallB151.two_sub_alphaC_mem n hn c hc
  have hneg (p : ℝ × ℝ) (hp : p ∈ P) : p.1 < 0 ∧ p.2 < 0 := by
    have H := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp
    exact ⟨H.2.1,H.2.2.2⟩
  have hX (p : ℝ × ℝ) (hp : p ∈ P) : 0 < |p.1| ∧ |p.1| ≤ 1 := by
    have H := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp
    refine ⟨abs_pos.mpr H.2.1.ne,?_⟩
    rw [abs_of_neg H.2.1]
    linarith [hu1.1,H.1]
  have hdu : ∀ p ∈ P, |partialU P Φ p| ≤ (1+P0)*|p.1|^(-1:ℝ) := by
    intro p hp
    exact duPhi_bound_of_asymptotic (hX p hp).1 (hX p hp).2 hcn (by linarith [hβ.1]) hP0.le (HDu.2.1 p hp)
  have hdv : ∀ p ∈ P, |partialV P Φ p| ≤ S := by
    intro p hp
    exact (HDv p hp).trans (mul_le_mul_of_nonneg_left
      (add_le_add (HM uIn hu1 p (Or.inl hp))
        (Real.rpow_le_one (hX p hp).1.le (hX p hp).2 (by positivity : 0 ≤ c^2+1))) hB.le)
  have hO : ∀ p ∈ P, |O p| ≤ C0 := by
    intro p hp
    rw [abs_of_pos (hchart.2.2.2.2.2.1 p hp)]
    exact ((HC0.1 p hp).2.2.2.1.2).trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_one (hX p hp).1.le (hX p hp).2 (sq_nonneg c)) hC0.le).trans_eq (mul_one _))
  have hrad : ∀ p ∈ P, 0 < r (Eiib299.chartW n p) := fun p hp => (HC0.1 p hp).1.2.2
  have hform (p : ℝ × ℝ) (hp : p ∈ P) :=
    (regionII_transport_formulas hn hc hΛ O (fun p => r (Eiib299.chartW n p)) Φ hchart hrad hp).2.1
  refine ⟨hform,?_,lapseU_continuous_extension hn hc hΛ hu1 hC0.le
    (by positivity : 0 ≤ 1+P0) hS hchart hO hdu hdv⟩
  intro p hp
  let b := coordV n (vCurve c Λ p.1)
  let pc : ℝ × ℝ := (p.1,b)
  have hseg := regionIIV_vertical (by omega : 1 ≤ n) hp
  have hpc : pc ∈ P := hseg.2 b ⟨le_rfl,hseg.1⟩
  have hRID : regionI c Λ uIn ⊆ D := fun q hq =>
    ⟨hq.1,hq.2.2.1,hq.2.2.2.trans_lt (Riixi300.xi_vCurve_neg_of_neg hcB.2.2 hΛ hq.2.1)⟩
  have hRIIData : regionII c Λ uIn ⊆ D := fun q hq =>
    ⟨hq.1,(hcurve q.1 ⟨hq.1,hq.2.1⟩).le.trans hq.2.2.1,hq.2.2.2⟩
  have hQR : MapsTo (Eiib299.chartW n) P (regionII c Λ uIn) := by
    rintro q ⟨z,hz,rfl⟩
    simpa only [Eiib299.chartW,SmallB151.negPow_coordV (by omega : 1 ≤ n) hz.2.2.2.le] using hz
  have hQD : MapsTo (Eiib299.chartW n) P D := fun q hq => hRIIData (hQR hq)
  have hpcRaw : Eiib299.chartW n pc = (p.1,vCurve c Λ p.1) := by
    refine Prod.ext ?_ ?_
    · rfl
    · exact SmallB151.negPow_coordV (by omega : 1 ≤ n)
        (Riixi300.xi_vCurve_neg_of_neg hcB.2.2 hΛ (hneg p hp).1).le
  have hRawRI : (p.1,vCurve c Λ p.1) ∈ regionI c Λ uIn :=
    ⟨((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp).1,
      (hneg p hp).1,(hcurve p.1 ⟨((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp).1,(hneg p hp).1⟩).le,le_rfl⟩
  have hLog : DifferentiableOn ℝ (fun q => Real.log (Ω2 q)) D :=
    (hSol.2.2.1.differentiableOn (by norm_num)).log (fun q hq => (hSol.2.2.2.2.2.1 q hq).ne')
  have htrace : |partialU P ℓ pc| ≤ T*|p.1|^(-1:ℝ) := by
    rw [chart_log_lapse_partialU (by omega : 1 ≤ n) (regionIIV_calculus hn hc hΛ).1
      (fun q hq => (hneg q hq).2) hQD (hSol.2.2.1.differentiableOn (by norm_num))
      hSol.2.2.2.2.2.1 hpc,hpcRaw]
    rw [← Model2.partialU_subset hRID hRI.2.1 hRawRI (hLog _ (hRID hRawRI))]
    exact HT uIn huT Ω2 r φ hRI hRIData _ hRawRI
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := p.2)
    (f := fun V => (Λ/2)*O (p.1,V)-partialU P Φ (p.1,V)*partialV P Φ (p.1,V)) (C := L/|p.1|) (by
      intro V hV
      rw [uIoc_of_le hseg.1] at hV
      have hq := hseg.2 V ⟨hV.1.le,hV.2⟩
      have H := lapse_mixed_weight_bound (Λ := Λ) (hX p hp).1 (hX p hp).2
        (by positivity : 0 ≤ 1+P0) (hO (p.1,V) hq) (hdu (p.1,V) hq) (hdv (p.1,V) hq)
      rw [abs_mul,abs_of_pos (hX p hp).1] at H
      rw [Real.norm_eq_abs]
      exact (le_div_iff₀ (hX p hp).1).2 (by dsimp only [L]; nlinarith only [H]))
  have hlen : |p.2-b| ≤ K := by
    rw [abs_of_nonneg (sub_nonneg.mpr hseg.1)]
    have H := Real.rpow_le_one (hX p hp).1.le (hX p hp).2 hβ.1.le
    rw [HK p.1]
    nlinarith [mul_le_mul_of_nonneg_left H hK.le,(hneg p hp).2]
  have hint' := hint.trans (mul_le_mul_of_nonneg_left hlen (div_nonneg hL (hX p hp).1.le))
  rw [Real.norm_eq_abs] at hint'
  rw [hform p hp]
  have ht := (abs_add_le _ _).trans (add_le_add htrace hint')
  apply ht.trans_eq
  rw [Real.rpow_neg_one]
  ring

/-- Graph node P:main-proposition-region-ii#lapse-first-derivative-u
(arXiv v1 L.1762–1768): the complete source formula, inverse-u bound and joint
extension with one U,C before both signs, times and actual source fields.
The full RI trace and every C0/scalar predecessor are instantiated. -/
theorem lapseFirstDerivativeU_of_centerData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let P := regionIIV n c Λ uIn
      let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω2 (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      let ℓ : ℝ × ℝ → ℝ := fun p => Real.log (O p)
      (∀ p ∈ P, partialU P ℓ p = partialU P ℓ (p.1,coordV n (vCurve c Λ p.1)) +
        ∫ V in coordV n (vCurve c Λ p.1)..p.2,
          (Λ/2)*O (p.1,V)-partialU P Φ (p.1,V)*partialV P Φ (p.1,V)) ∧
      (∀ p ∈ P, |partialU P ℓ p| ≤ C*|p.1|^(-1:ℝ)) ∧
      ∃ L : ℝ × ℝ → ℝ, ContinuousOn L (P ∪ coneC0Minus uIn) ∧ EqOn L (partialU P ℓ) P := by
  let q := (2*(n:ℝ)-1)/(2*n)
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 ≤ q := by dsimp [q]; exact div_nonneg (by linarith) (by positivity)
  let cp := Real.sqrt q
  have hp : cp^2 = (2*(n:ℝ)-1)/(2*n) := Real.sq_sqrt hq
  have hm : (-cp)^2 = (2*(n:ℝ)-1)/(2*n) := by simpa only [neg_sq] using hp
  obtain ⟨UP,hUP,CP,hCP,HP⟩ := lapseU_fixedC n hn Λ hΛ A hA cp hp
  obtain ⟨UN,hUN,CN,hCN,HN⟩ := lapseU_fixedC n hn Λ hΛ A hA (-cp) hm
  refine ⟨min UP UN,lt_min hUP hUN,max CP CN,hCP.trans_le (le_max_left _ _),?_⟩
  intro c hc uIn huIn Ω2 r φ D hSol hData hCurve P O Φ ℓ
  have huP : uIn ∈ Ico (-UP) 0 := ⟨by linarith [huIn.1,min_le_left UP UN],huIn.2⟩
  have huN : uIn ∈ Ico (-UN) 0 := ⟨by linarith [huIn.1,min_le_right UP UN],huIn.2⟩
  have hs : c = cp ∨ c = -cp := (sq_eq_sq_iff_eq_or_eq_neg).mp (hc.trans hp.symm)
  rcases hs with rfl | rfl
  · have H := HP uIn huP Ω2 r φ hSol hData hCurve
    refine ⟨H.1,?_,H.2.2⟩
    intro p hpP
    exact (H.2.1 p hpP).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have H := HN uIn huN Ω2 r φ hSol hData hCurve
    refine ⟨H.1,?_,H.2.2⟩
    intro p hpP
    exact (H.2.1 p hpP).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end CriticalCollapse.RiiOwnerB
