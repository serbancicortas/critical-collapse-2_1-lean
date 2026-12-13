module

public import CriticalCollapse.Proofs.RiiOwnerB.AuditFirstScalarClosedSource
public import CriticalCollapse.Proofs.RiiOwnerB.AuditOutgoingLapseBound
public import CriticalCollapse.Proofs.RiiOwnerB.AuditOutgoingLapseExtension

@[expose] public section

namespace CriticalCollapse.RiiOwnerB.AuditFix

open Set DoubleNull

/-- Graph node P:main-proposition-region-ii#lapse-first-derivative-V
(arXiv v1 L.1769–1781): the full source formula, Region I relation and trace
estimate, precise outgoing bound and joint extension, at a fixed canonical
sign. Every source predecessor is instantiated internally. -/
theorem lapseV_fixedC (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) (c : ℝ) (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let P := regionIIV n c Λ uIn
      let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω2 (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      let ℓ : ℝ × ℝ → ℝ := fun p => Real.log (O p)
      (∀ p ∈ P, partialV P ℓ p = partialV P ℓ (uCurve c Λ (-|p.2|^(2*n)),p.2)+
        ∫ t in uCurve c Λ (-|p.2|^(2*n))..p.1,
          (Λ/2)*O (t,p.2)-partialU P Φ (t,p.2)*partialV P Φ (t,p.2)) ∧
      (∀ q ∈ regionI c Λ uIn,
        Real.log (2*(n:ℝ)*|q.2|^(c^2)*Ω2 q) =
          4*c^2*Real.log (1+Real.sqrt (q.2/q.1))+
            (Real.log (Ω2 q)-Real.log (garfinkleOmega2 c q))+
            Real.log (2*(n:ℝ)*(4:ℝ)^(-2*c^2)*|q.1|^(c^2)) ∧
        |partialV (regionI c Λ uIn) (fun q => Real.log (2*(n:ℝ)*|q.2|^(c^2)*Ω2 q)) q| ≤
          C*|q.1|^(-(1/2):ℝ)*|q.2|^(-(1/2):ℝ)) ∧
      (∀ p ∈ P, |partialV P ℓ p|+|partialV P ℓ (uCurve c Λ (-|p.2|^(2*n)),p.2)| ≤
        C*(|p.1|^(c^2+1)+|p.2|^((n:ℝ)-1)*|uCurve c Λ (-|p.2|^(2*n))|^(-(1/2):ℝ))) ∧
      ∃ L₀ : ℝ × ℝ → ℝ, ContinuousOn L₀ (P ∪ coneC0Minus uIn) ∧ EqOn L₀ (partialV P ℓ) P := by
  obtain ⟨UC,hUC,C0,hC0,HC⟩ := riiC0BAndC0X_of_centerData n hn Λ hΛ A hA
  obtain ⟨UD,hUD,P0,hP0,HD⟩ := riiDuphi_of_centerData n hn Λ hΛ A hA
  obtain ⟨US,hUS,B,hB,HS⟩ := dVPhiFirstDerivatives_of_centerData n hn Λ hΛ A hA
  obtain ⟨UL,hUL,T,hT,HL⟩ := outgoingLapse_bound_fixedC n hn Λ hΛ A hA c hc
  obtain ⟨UT,hUT,TR,hTR,HT⟩ := outgoing_lapse_trace_bound hn c Λ hc hΛ
  obtain ⟨UG,hUG,HG⟩ := globalBootstrap_of_centerData n hn Λ hΛ A hA
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,UC,UD,US,UL,UT,UG] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U,hU,max T TR,hT.trans_le (le_max_left _ _),?_⟩
  intro uIn huIn Ω2 r φ D hSol hData hCurve P O Φ ℓ
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1,HU UC (by simp)],huIn.2⟩
  have huD : uIn ∈ Ico (-UD) 0 := ⟨by linarith [huIn.1,HU UD (by simp)],huIn.2⟩
  have huS : uIn ∈ Ico (-US) 0 := ⟨by linarith [huIn.1,HU US (by simp)],huIn.2⟩
  have huL : uIn ∈ Ico (-UL) 0 := ⟨by linarith [huIn.1,HU UL (by simp)],huIn.2⟩
  have huT : uIn ∈ Ico (-UT) 0 := ⟨by linarith [huIn.1,HU UT (by simp)],huIn.2⟩
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1,HU UG (by simp)],huIn.2⟩
  have hu1 : uIn ∈ Ico (-1:ℝ) 0 := ⟨by linarith [huIn.1,HU 1 (by simp)],huIn.2⟩
  have H0 := HC c hc uIn huC Ω2 r φ hSol hData hCurve
  have HDu := HD c hc uIn huD Ω2 r φ hSol hData hCurve
  have Hφ := HS c hc uIn huS Ω2 r φ hSol hData hCurve
  have HLog := HL uIn huL Ω2 r φ hSol hData hCurve
  obtain ⟨hRI,hRIData,hRII,_,_⟩ := HG c hc uIn huG Ω2 r φ hSol hData hCurve
  have hchart := regionII_source_chart_solution (by omega : 1 ≤ n) 2 hRII
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hcB := Phia285.canonicalParameter_bounds hn hc
  have hcn : |c| ≤ 1 := abs_le.mpr ⟨by nlinarith [hcB.2.1],by nlinarith [hcB.2.1]⟩
  have hβ := SmallB151.two_sub_alphaC_mem n hn c hc
  obtain ⟨_,_,_,W₀,_,_,_,_,_,_,_,_,_,_,hW,eW,_,_,_,_⟩ := H0.2
  obtain ⟨A₀,hA₀,eA₀,_⟩ := HDu.2.2
  obtain ⟨B₀,_,hB₀,eB₀,_,_⟩ := Hφ.2.2
  have hO₀ : ContinuousOn (fun p => W₀ p^2) (P ∪ coneC0Minus uIn) := hW.pow 2
  have eO₀ : EqOn (fun p => W₀ p^2) O P := by
    intro p hp
    dsimp only
    rw [eW hp,Real.sq_sqrt (hchart.2.2.2.2.2.1 p hp).le]
  have hneg (p : ℝ × ℝ) (hp : p ∈ P) : p.1 < 0 ∧ p.2 < 0 := by
    have H := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp
    exact ⟨H.2.1,H.2.2.2⟩
  have hdu : ∀ p ∈ P, |partialU P Φ p| ≤ (1+P0)*|p.1|^(-1:ℝ) := by
    intro p hp
    have H := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp
    have hx : 0 < |p.1| := abs_pos.mpr H.2.1.ne
    have hx1 : |p.1| ≤ 1 := by rw [abs_of_neg H.2.1]; linarith [hu1.1,H.1]
    exact duPhi_bound_of_asymptotic hx hx1 hcn (by linarith [hβ.1]) hP0.le (HDu.2.1 p hp)
  have htrace : ∀ p ∈ P,
      |partialV P ℓ (uCurve c Λ (-|p.2|^(2*n)),p.2)| ≤ T*
        (|uCurve c Λ (-|p.2|^(2*n))|^(c^2+1)+|p.2|^((n:ℝ)-1)*
          |uCurve c Λ (-|p.2|^(2*n))|^(-(1/2):ℝ)) := by
    intro p hp
    have hh := regionIIV_horizontal hn hc hΛ hp
    have ht := hh.2 _ ⟨hh.1,le_rfl⟩
    have H := (HLog _ ht).1
    nlinarith only [H,abs_nonneg (partialV P ℓ (uCurve c Λ (-|p.2|^(2*n)),p.2))]
  obtain ⟨L₀,hL₀,eL₀⟩ := outgoingLapse_continuous_extension hn hc hΛ hu1 hC0.le
    (by positivity : 0 ≤ 1+P0) hB.le hT.le hchart hO₀ hA₀ hB₀ eO₀ eA₀ eB₀
    (fun p hp => by rw [abs_of_pos (hchart.2.2.2.2.2.1 p hp)]; exact (H0.1.1 p hp).2.2.2.1.2)
    hdu (fun p hp => (Hφ.2.1 p hp).1) htrace
  refine ⟨?_,?_,?_,L₀,hL₀,eL₀⟩
  · intro p hp
    exact (regionII_transport_formulas hn hc hΛ O (fun p => r (Eiib299.chartW n p)) Φ hchart
      (fun p hp => (H0.1.1 p hp).1.2.2) hp).2.2
  · intro q hq
    have hD0 : q ∈ GarfExact.D0 :=
      ⟨hq.2.2.1,hq.2.2.2.trans_lt (Riixi300.xi_vCurve_neg_of_neg hcB.2.2 hΛ hq.2.1)⟩
    refine ⟨lapse_renormalized_log_decomposition c (n:ℝ) (Ω2 q)
      (by exact_mod_cast (by omega : 0 < n)) (hRI.2.2.2.2.2.1 q hq) hD0,?_⟩
    exact (HT uIn huT Ω2 r φ hRI hRIData q hq).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))
  · intro p hp
    exact (HLog p hp).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-- Graph node P:main-proposition-region-ii#lapse-first-derivative-V
(arXiv v1 L.1769–1781): every displayed source clause, at common U,C before
both canonical signs, times and actual source fields. -/
theorem lapseFirstDerivativeV_of_centerData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) → ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let P := regionIIV n c Λ uIn
      let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω2 (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      let ℓ : ℝ × ℝ → ℝ := fun p => Real.log (O p)
      (∀ p ∈ P, partialV P ℓ p = partialV P ℓ (uCurve c Λ (-|p.2|^(2*n)),p.2)+
        ∫ t in uCurve c Λ (-|p.2|^(2*n))..p.1,
          (Λ/2)*O (t,p.2)-partialU P Φ (t,p.2)*partialV P Φ (t,p.2)) ∧
      (∀ q ∈ regionI c Λ uIn,
        Real.log (2*(n:ℝ)*|q.2|^(c^2)*Ω2 q) =
          4*c^2*Real.log (1+Real.sqrt (q.2/q.1))+
            (Real.log (Ω2 q)-Real.log (garfinkleOmega2 c q))+
            Real.log (2*(n:ℝ)*(4:ℝ)^(-2*c^2)*|q.1|^(c^2)) ∧
        |partialV (regionI c Λ uIn) (fun q => Real.log (2*(n:ℝ)*|q.2|^(c^2)*Ω2 q)) q| ≤
          C*|q.1|^(-(1/2):ℝ)*|q.2|^(-(1/2):ℝ)) ∧
      (∀ p ∈ P, |partialV P ℓ p|+|partialV P ℓ (uCurve c Λ (-|p.2|^(2*n)),p.2)| ≤
        C*(|p.1|^(c^2+1)+|p.2|^((n:ℝ)-1)*|uCurve c Λ (-|p.2|^(2*n))|^(-(1/2):ℝ))) ∧
      ∃ L₀ : ℝ × ℝ → ℝ, ContinuousOn L₀ (P ∪ coneC0Minus uIn) ∧ EqOn L₀ (partialV P ℓ) P := by
  let q := (2*(n:ℝ)-1)/(2*n)
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 ≤ q := by dsimp [q]; exact div_nonneg (by linarith) (by positivity)
  let cp := Real.sqrt q
  have hp : cp^2 = (2*(n:ℝ)-1)/(2*n) := Real.sq_sqrt hq
  have hm : (-cp)^2 = (2*(n:ℝ)-1)/(2*n) := by simpa only [neg_sq] using hp
  obtain ⟨UP,hUP,CP,hCP,HP⟩ := lapseV_fixedC n hn Λ hΛ A hA cp hp
  obtain ⟨UN,hUN,CN,hCN,HN⟩ := lapseV_fixedC n hn Λ hΛ A hA (-cp) hm
  refine ⟨min UP UN,lt_min hUP hUN,max CP CN,hCP.trans_le (le_max_left _ _),?_⟩
  intro c hc uIn huIn Ω2 r φ D hSol hData hCurve P O Φ ℓ
  have huP : uIn ∈ Ico (-UP) 0 := ⟨by linarith [huIn.1,min_le_left UP UN],huIn.2⟩
  have huN : uIn ∈ Ico (-UN) 0 := ⟨by linarith [huIn.1,min_le_right UP UN],huIn.2⟩
  have hs : c = cp ∨ c = -cp := (sq_eq_sq_iff_eq_or_eq_neg).mp (hc.trans hp.symm)
  rcases hs with rfl | rfl
  · have H := HP uIn huP Ω2 r φ hSol hData hCurve
    refine ⟨H.1,?_,?_,H.2.2.2⟩
    · intro q hqRI
      refine ⟨(H.2.1 q hqRI).1,?_⟩
      exact (H.2.1 q hqRI).2.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))
    · intro p hpP
      exact (H.2.2.1 p hpP).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have H := HN uIn huN Ω2 r φ hSol hData hCurve
    refine ⟨H.1,?_,?_,H.2.2.2⟩
    · intro q hqRI
      refine ⟨(H.2.1 q hqRI).1,?_⟩
      exact (H.2.1 q hqRI).2.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))
    · intro p hpP
      exact (H.2.2.1 p hpP).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end CriticalCollapse.RiiOwnerB.AuditFix
