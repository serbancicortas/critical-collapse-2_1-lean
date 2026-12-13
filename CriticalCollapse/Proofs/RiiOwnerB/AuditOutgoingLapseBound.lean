module

public import CriticalCollapse.Proofs.RiiOwnerB.DvPhiClosedSource
public import CriticalCollapse.Proofs.RiiOwnerB.OutgoingLapseChart
public import CriticalCollapse.Proofs.RiiOwnerB.AuditOutgoingLapseIntegral
public import CriticalCollapse.Proofs.RiiOwnerB.SourceTransport

@[expose] public section

namespace CriticalCollapse.RiiOwnerB.AuditFix

open Set DoubleNull

/-- Graph node P:main-proposition-region-ii#lapse-first-derivative-V
(arXiv v1 L.1769–1781): the actual outgoing logarithmic lapse derivative and
its actual matching trace satisfy the precise source estimate. A global
bound is proved simultaneously, without assuming any C0X extension. -/
theorem outgoingLapse_bound_fixedC (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) (c : ℝ) (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let P := regionIIV n c Λ uIn
      let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω2 (Eiib299.chartW n p)
      let ℓ : ℝ × ℝ → ℝ := fun p => Real.log (O p)
      ∀ p ∈ P,
        (|partialV P ℓ p|+|partialV P ℓ (uCurve c Λ (-|p.2|^(2*n)),p.2)| ≤
          C*(|p.1|^(c^2+1)+|p.2|^((n:ℝ)-1)*|uCurve c Λ (-|p.2|^(2*n))|^(-(1/2):ℝ))) ∧
        |partialV P ℓ p| ≤ C := by
  obtain ⟨UC,hUC,C0,hC0,HC⟩ := riiC0B_of_centerData n hn Λ hΛ A hA
  obtain ⟨UD,hUD,P0,hP0,HD⟩ := riiDuphi_of_centerData n hn Λ hΛ A hA
  obtain ⟨UV,hUV,B,hB,HV⟩ := riiDvphiB_of_centerData n hn Λ hΛ A hA
  obtain ⟨UG,hUG,HG⟩ := globalBootstrap_of_centerData n hn Λ hΛ A hA
  obtain ⟨UT,hUT,T,hT,HT⟩ := outgoing_lapse_trace_bound hn c Λ hc hΛ
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have heq := (Riia291.choiceDelta_parameters hn hc).1
  have hex := secondScalar_majorant_exponents (n:ℝ) hnR
  dsimp only at hex
  rw [← hc,← heq] at hex
  obtain ⟨M,hM,HM⟩ := regionII_monomial_bounded hn hc hΛ (a := -(1/2:ℝ))
    (b := (n:ℝ)-1) (by linarith) (by nlinarith [hex.2.2.2.1])
  let G := |Λ|/2*C0+(1+P0)*B
  let T0 := 2*(n:ℝ)*T
  let C := (2*T0+2*G)*(M+2)
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hT0 : 0 < T0 := by dsimp [T0]; positivity
  have hCC : 2*T0+2*G ≤ C := by dsimp [C]; nlinarith
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,UC,UD,UV,UG,UT] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U,hU,C,by dsimp [C]; positivity,?_⟩
  intro uIn huIn Ω2 r φ D hSol hData hCurve P O ℓ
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
  have hRID : regionI c Λ uIn ⊆ D := fun q hq =>
    ⟨hq.1,hq.2.2.1,hq.2.2.2.trans_lt (Riixi300.xi_vCurve_neg_of_neg hcB.2.2 hΛ hq.2.1)⟩
  have hRIIData : regionII c Λ uIn ⊆ D := fun q hq =>
    ⟨hq.1,(hcurve q.1 ⟨hq.1,hq.2.1⟩).le.trans hq.2.2.1,hq.2.2.2⟩
  have hQR : MapsTo (Eiib299.chartW n) P (regionII c Λ uIn) := by
    rintro q ⟨z,hz,rfl⟩
    simpa only [Eiib299.chartW,SmallB151.negPow_coordV (by omega : 1 ≤ n) hz.2.2.2.le] using hz
  have hQD : MapsTo (Eiib299.chartW n) P D := fun q hq => hRIIData (hQR hq)
  let F : ℝ × ℝ → ℝ := fun q => Real.log (2*(n:ℝ)*|q.2|^(c^2)*Ω2 q)
  have hF : DifferentiableOn ℝ F D := renormalized_lapse_differentiable
    (fun q hq => hq.2.2) (hSol.2.2.1.differentiableOn (by norm_num)) hSol.2.2.2.2.2.1 c (n:ℝ)
    (by exact_mod_cast (by omega : 0 < n))
  intro p hp
  let a := uCurve c Λ (-|p.2|^(2*n))
  let pc : ℝ × ℝ := (a,p.2)
  have hseg := regionIIV_horizontal hn hc hΛ hp
  have hpc : pc ∈ P := hseg.2 a ⟨hseg.1,le_rfl⟩
  have hraw := hQR hpc
  have hrawRI : Eiib299.chartW n pc ∈ regionI c Λ uIn := by
    have hv := Riid288.vCurve_uCurve (v := -|p.2|^(2*n)) (sq_pos_of_ne_zero hcB.2.2) hΛ
      (by exact neg_neg_of_pos (pow_pos (abs_pos.mpr (hneg p hp).2.ne) _))
    have hvc : vCurve c Λ (Eiib299.chartW n pc).1 = (Eiib299.chartW n pc).2 := hv
    exact ⟨hraw.1,hraw.2.1,((hcurve _ ⟨hraw.1,hraw.2.1⟩).le.trans_eq hvc),hvc.symm.le⟩
  have htrace : |partialV P ℓ pc| ≤ T0*|p.2|^((n:ℝ)-1)*|a|^(-(1/2):ℝ) := by
    rw [chart_log_lapse_partialV (by omega : 1 ≤ n) hc hchart.2.1
      (fun q hq => (hneg q hq).2) hQD (fun q hq => hq.2.2)
      (hSol.2.2.1.differentiableOn (by norm_num)) hSol.2.2.2.2.2.1 hpc]
    have hJpos : 0 < 2*(n:ℝ)*|pc.2|^(2*(n:ℝ)-1) := by
      have hN : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hy : 0 < |pc.2| := abs_pos.mpr (hneg pc hpc).2.ne
      positivity
    rw [← Model2.partialV_subset hRID hRI.2.1 hrawRI (hF _ (hRID hrawRI)),abs_mul,
      abs_of_pos hJpos]
    have H := mul_le_mul_of_nonneg_left (HT uIn huT Ω2 r φ hRI hRIData _ hrawRI)
      (by positivity : 0 ≤ 2*(n:ℝ)*|pc.2|^(2*(n:ℝ)-1))
    apply H.trans_eq
    dsimp only [Eiib299.chartW,pc,T0]
    rw [abs_neg,abs_of_nonneg (pow_nonneg (abs_nonneg p.2) _),← Real.rpow_natCast,
      ← Real.rpow_mul (abs_nonneg p.2)]
    push_cast
    have hy : 0 < |p.2| := abs_pos.mpr (hneg p hp).2.ne
    calc
      _ = 2*(n:ℝ)*T*|a|^(-(1/2):ℝ)*
          (|p.2|^(2*(n:ℝ)-1)*|p.2|^((2*(n:ℝ))*(-(1/2):ℝ))) := by ring
      _ = _ := by
        rw [← Real.rpow_add hy,show 2*(n:ℝ)-1+(2*(n:ℝ))*(-(1/2):ℝ) = (n:ℝ)-1 by ring]
        ring
  have hform := (regionII_transport_formulas hn hc hΛ O (fun q => r (Eiib299.chartW n q))
    (fun q => φ (Eiib299.chartW n q)) hchart (fun q hq => (HC0.1 q hq).1.2.2) hp).2.2
  have H := outgoing_lapse_integral_bound hseg.1 (hneg pc hpc).1 (sq_nonneg c) (abs_nonneg p.2)
    hT0.le hG hform htrace (by
      intro t ht
      have htP := hseg.2 t ht
      have hdu := duPhi_bound_of_asymptotic (hX (t,p.2) htP).1 (hX (t,p.2) htP).2 hcn
        (by linarith [hβ.1]) hP0.le (HDu.2.1 (t,p.2) htP)
      have hO : |O (t,p.2)| ≤ C0*|t|^(c^2) := by
        rw [abs_of_pos (hchart.2.2.2.2.2.1 _ htP)]
        exact (HC0.1 _ htP).2.2.2.1.2
      have HB := outgoing_lapse_pointwise_majorant (Λ := Λ) (hX (t,p.2) htP).1 (abs_nonneg p.2)
        hC0.le (by positivity : 0 ≤ 1+P0) hO hdu (HDv (t,p.2) htP)
      simpa only [abs_of_neg (hneg (t,p.2) htP).1] using HB)
  refine ⟨H.trans (mul_le_mul_of_nonneg_right hCC (by positivity)),?_⟩
  have HP := Real.rpow_le_one (hX p hp).1.le (hX p hp).2 (by positivity : 0 ≤ c^2+1)
  have HM' := HM uIn hu1 pc (Or.inl hpc)
  have H' := H.trans (mul_le_mul_of_nonneg_left (add_le_add HP HM') (by positivity : 0 ≤ 2*T0+2*G))
  dsimp [C]
  nlinarith only [H',abs_nonneg (partialV P ℓ pc),hG,hT0,hM]

end CriticalCollapse.RiiOwnerB.AuditFix
