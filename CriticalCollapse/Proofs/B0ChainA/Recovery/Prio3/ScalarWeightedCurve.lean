module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.ScalarThirdCurve
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.ScalarCorrection
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CurveCorrectionWeights
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.SourceSmooth
public import CriticalCollapse.Proofs.RiiOwnerB.VanishingTrace

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3
open Set MeasureTheory Filter Topology DoubleNull RiiOwnerB RiiOwnerC

/-- Matching-curve clause of graph node P:main-proposition-region-ii#dV3-phi
(arXiv v1 L.1844). The actual twice-differentiated weighted trace is O(|V|^(n-3))
and has a joint zero extension. Every RI/Garfinkle, lower-jet and smoothness
input is instantiated internally. The standing A is universally quantified. -/
theorem scalarThird_weighted_curve_fixedC (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) (c : ℝ) (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) :
    ∃ U > 0, ∃ T > 0, ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω r φ →
      let P := regionIIV n c Λ uIn
      let ρ : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      let trace := fun p : ℝ × ℝ => partialV P (partialV P
        (fun q => Real.sqrt (ρ q)*partialV P Φ q)) (uCurve c Λ (-|p.2|^(2*n)),p.2)
      (∀ p ∈ P, |trace p| ≤ T*|p.2|^((n:ℝ)-3)) ∧
      ∃ F : ℝ × ℝ → ℝ, ContinuousOn F (P ∪ coneC0Minus uIn) ∧ EqOn F trace P ∧
        ∀ p ∈ coneC0Minus uIn, F p = 0 := by
  obtain ⟨UT,hUT,T0,hT0,HT⟩ := scalarThird_curve_pure_bound n hn Λ hΛ A hA c hc
  obtain ⟨UG,hUG,Cg,hCg,HG⟩ := scalarThird_correction_of_centerData n hn Λ hΛ A hA
  obtain ⟨UC,hUC,C0,hC0,HC⟩ := sourceC0Contracts n hn Λ hΛ A hA
  obtain ⟨US,hUS,HS⟩ := sourceSmooth_of_centerData n hn Λ hΛ
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hβ := SmallB151.two_sub_alphaC_mem n hn c hc
  obtain ⟨Ymax,hYmax,HYmax⟩ := regionII_monomial_bounded hn hc hΛ (a:=0) (b:=1)
    (by norm_num) (by simpa using hβ.1.le)
  let K := Riid288.curveK c Λ
  have hK : 0 < K := Riid288.curveK_pos c hΛ
  let W := K^(-((n:ℝ)-3)/(2*n))+Real.sqrt K+Ymax
  have hW : 0 < W := by dsimp [W]; positivity
  let T := T0+Cg*W
  have hT : 0 < T := by dsimp [T]; positivity
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,UT,UG,UC,US] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U,hU,T,hT,?_⟩
  intro uIn huIn Ω r φ D hSol hData hCurve P ρ Φ trace
  have hu1 : uIn ∈ Ico (-1:ℝ) 0 := ⟨by linarith [huIn.1,HU 1 (by simp)],huIn.2⟩
  have huT : uIn ∈ Ico (-UT) 0 := ⟨by linarith [huIn.1,HU UT (by simp)],huIn.2⟩
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1,HU UG (by simp)],huIn.2⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1,HU UC (by simp)],huIn.2⟩
  have huS : uIn ∈ Ico (-US) 0 := ⟨by linarith [huIn.1,HU US (by simp)],huIn.2⟩
  have Ht := HT uIn huT Ω r φ hSol hData hCurve
  have Hg := HG c hc uIn huG Ω r φ hSol hData hCurve
  have Hc := (HC c hc uIn huC Ω r φ hSol hData hCurve).1
  have Hs := HS c hc uIn huS Ω r φ hSol hData
  have h3 := solution_all_orders hSol Hs.2 3 (by norm_num)
  have hsub : regionII c Λ uIn ⊆ D := by
    change regionII c Λ uIn ⊆ {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
    rw [Hs.1]
    exact subset_union_right
  have hne := (Phia285.canonicalParameter_bounds hn hc).2.2
  have hRII := Model2.isDoubleNullSolution_mono h3 hsub (Phias301.regionII_uniqueDiffOn hne hΛ)
  have hP := regionII_source_chart_solution (by omega : 1 ≤ n) 3 hRII
  have hneg (p : ℝ × ℝ) (hp : p ∈ P) : p.1 < 0 ∧ p.2 < 0 := by
    have H := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp
    exact ⟨H.2.1,H.2.2.2⟩
  have hrpos : ∀ p ∈ P, 0 < ρ p := by
    intro p hp
    exact (mul_pos (inv_pos.mpr hC0) (abs_pos.mpr (hneg p hp).1.ne)).trans_le (Hc.2.1 p hp).1.1
  have Hbound : ∀ p ∈ P, |trace p| ≤ T*|p.2|^((n:ℝ)-3) := by
    intro p hp
    let a := uCurve c Λ (-|p.2|^(2*n))
    let pc : ℝ × ℝ := (a,p.2)
    have hs := regionIIV_horizontal hn hc hΛ hp
    have hpc : pc ∈ P := hs.2 _ ⟨hs.1,le_rfl⟩
    have hm : 0 < |a| := abs_pos.mpr (hneg pc hpc).1.ne
    have hm1 : |a| ≤ 1 := by
      have HH := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn pc).1 hpc
      rw [abs_of_neg (hneg pc hpc).1]
      linarith [hu1.1,HH.1]
    have hy := abs_pos.mpr (hneg p hp).2.ne
    have hymax := HYmax uIn hu1 p (Or.inl hp)
    simp only [Real.rpow_one,Real.rpow_zero,mul_one] at hymax
    have hw := scalarThird_curve_correction_weights hy hm hm1 hK hnR (sq_nonneg c)
      hymax (matching_curve_power hn hc hΛ hp)
    have hg := (Hg.1 pc hpc).trans (mul_le_mul_of_nonneg_left hw hCg.le)
    have hid := scalarThird_weighted_identity hP hrpos hpc
    have ht := Ht p hp
    change |trace p| ≤ _
    have hsum := (abs_add_le
      (Real.sqrt (ρ pc)*partialV P (partialV P (partialV P Φ)) pc)
      ((ρ pc)^(-1/2:ℝ)*partialV P ρ pc*partialV P (partialV P Φ) pc+
        ((1/2:ℝ)*(ρ pc)^(-1/2:ℝ)*partialV P (partialV P ρ) pc-
          (1/4:ℝ)*(ρ pc)^(-3/2:ℝ)*(partialV P ρ pc)^2)*partialV P Φ pc)).trans
        (add_le_add ht hg)
    have he : trace p = Real.sqrt (ρ pc)*partialV P (partialV P (partialV P Φ)) pc+
        ((ρ pc)^(-1/2:ℝ)*partialV P ρ pc*partialV P (partialV P Φ) pc+
          ((1/2:ℝ)*(ρ pc)^(-1/2:ℝ)*partialV P (partialV P ρ) pc-
            (1/4:ℝ)*(ρ pc)^(-3/2:ℝ)*(partialV P ρ pc)^2)*partialV P Φ pc) := by
      dsimp only [trace]
      rw [hid]
      ring
    rw [he]
    exact hsum.trans_eq (by dsimp [T,W]; ring)
  refine ⟨Hbound,?_⟩
  have hρ2 : ContDiffOn ℝ 2 ρ P := hP.2.2.2.1.of_le (by norm_num)
  have hsqrt : ContDiffOn ℝ 2 (fun p => Real.sqrt (ρ p)) P := by
    simpa only [Real.sqrt_eq_rpow] using hρ2.rpow_const_of_ne (p:=(1/2:ℝ)) (fun p hp => (hrpos p hp).ne')
  have hw2 := hsqrt.mul (contDiffOn_partialV (n:=2) hP.2.2.2.2.1 hP.2.1)
  have hc2 := (contDiffOn_partialV (n:=0) (contDiffOn_partialV (n:=1) hw2 hP.2.1) hP.2.1).continuousOn
  have ha := (matching_endpoint_continuous hn hc hΛ).1
  have hmapc : Continuous (fun p : ℝ × ℝ => (uCurve c Λ (-|p.2|^(2*n)),p.2)) :=
    (ha.comp continuous_snd).prodMk continuous_snd
  have htracec : ContinuousOn trace P := hc2.comp hmapc.continuousOn (by
    intro p hp
    have hs := regionIIV_horizontal hn hc hΛ hp
    exact hs.2 _ ⟨hs.1,le_rfl⟩)
  have hminus : (P ∪ coneC0Minus uIn) ∩ {p : ℝ × ℝ | p.2 < 0} ⊆ P := by
    rintro p ⟨hp,hv⟩
    rcases hp with hp | hp
    · exact hp
    · exact False.elim (hv.ne hp.2.2)
  obtain ⟨F,hF,eF,zF⟩ := vanishing_trace_extension hT.le (by linarith : 0 < (n:ℝ)-3)
    (Q:=P ∪ coneC0Minus uIn)
    (by intro p hp; rcases hp with hp | hp; exact (hneg p hp).2.le; exact hp.2.2.le)
    (htracec.mono hminus) (by intro p hp hv; exact Hbound p (hminus ⟨hp,hv⟩))
  refine ⟨F,hF,?_,?_⟩
  · intro p hp
    exact eF ⟨Or.inl hp,(hneg p hp).2⟩
  · intro p hp
    exact zF p (Or.inr hp) hp.2.2

end CriticalCollapse.B0ChainARecovery.Prio3

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3
open Set

/-- Matching-curve clause of P:main-proposition-region-ii#dV3-phi (L.1785),
with a common coefficient and cutoff before both canonical signs. -/
theorem scalarThird_weighted_curve (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ T > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω r φ →
      let P := regionIIV n c Λ uIn
      let ρ : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      let trace := fun p : ℝ × ℝ => partialV P (partialV P
        (fun q => Real.sqrt (ρ q)*partialV P Φ q)) (uCurve c Λ (-|p.2|^(2*n)),p.2)
      (∀ p ∈ P, |trace p| ≤ T*|p.2|^((n:ℝ)-3)) ∧
      ∃ F : ℝ × ℝ → ℝ, ContinuousOn F (P ∪ coneC0Minus uIn) ∧ EqOn F trace P ∧
        ∀ p ∈ coneC0Minus uIn, F p = 0 := by
  let q := (2*(n:ℝ)-1)/(2*n)
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 ≤ q := by dsimp [q]; exact div_nonneg (by linarith) (by positivity)
  let cp := Real.sqrt q
  have hp : cp^2 = (2*(n:ℝ)-1)/(2*n) := Real.sq_sqrt hq
  have hm : (-cp)^2 = (2*(n:ℝ)-1)/(2*n) := by simpa only [neg_sq] using hp
  obtain ⟨UP,hUP,TP,hTP,HP⟩ := scalarThird_weighted_curve_fixedC n hn Λ hΛ A hA cp hp
  obtain ⟨UN,hUN,TN,hTN,HN⟩ := scalarThird_weighted_curve_fixedC n hn Λ hΛ A hA (-cp) hm
  refine ⟨min UP UN,lt_min hUP hUN,max TP TN,hTP.trans_le (le_max_left _ _),?_⟩
  intro c hc uIn huIn Ω r φ D hSol hData hCurve P ρ Φ trace
  have huP : uIn ∈ Ico (-UP) 0 := ⟨by linarith [huIn.1,min_le_left UP UN],huIn.2⟩
  have huN : uIn ∈ Ico (-UN) 0 := ⟨by linarith [huIn.1,min_le_right UP UN],huIn.2⟩
  have hs : c = cp ∨ c = -cp := (sq_eq_sq_iff_eq_or_eq_neg).mp (hc.trans hp.symm)
  rcases hs with rfl | rfl
  · have H := HP uIn huP Ω r φ hSol hData hCurve
    exact ⟨fun p hpP => (H.1 p hpP).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),H.2⟩
  · have H := HN uIn huN Ω r φ hSol hData hCurve
    exact ⟨fun p hpP => (H.1 p hpP).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),H.2⟩

end CriticalCollapse.B0ChainARecovery.Prio3
