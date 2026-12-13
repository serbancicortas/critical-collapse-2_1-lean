module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedTraceSource
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.SourceSmooth
public import CriticalCollapse.Proofs.RiiOwnerB.VanishingTrace

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3
open Set DoubleNull RiiOwnerB

/-- Joint zero extension of the actual cancelled matching trace at paper
L.1807--1813. This analytic helper takes a trace estimate, which the following
source-data export proves internally. -/
theorem combinedTrace_extension {n : ℕ} (hn : 4 ≤ n) {c Λ uIn T : ℝ}
    (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) (hΛ : Λ < 0) (hT : 0 ≤ T)
    {O R Φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 4 Λ (regionIIV n c Λ uIn) O R Φ)
    (htrace : ∀ p ∈ regionIIV n c Λ uIn,
      |(partialV (regionIIV n c Λ uIn))^[3] (fun q => Real.log (O q)+2*c*Φ q)
        (uCurve c Λ (-|p.2|^(2*n)),p.2)| ≤ T*|p.2|^((n:ℝ)-2)) :
    ∃ T₀ : ℝ × ℝ → ℝ,
      ContinuousOn T₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn T₀ (fun p => (partialV (regionIIV n c Λ uIn))^[3]
        (fun q => Real.log (O q)+2*c*Φ q) (uCurve c Λ (-|p.2|^(2*n)),p.2))
        (regionIIV n c Λ uIn) ∧ ∀ p ∈ coneC0Minus uIn, T₀ p=0 := by
  let P := regionIIV n c Λ uIn
  let Q := P ∪ coneC0Minus uIn
  let a := fun V : ℝ => uCurve c Λ (-|V|^(2*n))
  let J := fun p => Real.log (O p)+2*c*Φ p
  have hJ : ContDiffOn ℝ 4 J P :=
    (hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')).add
      (contDiffOn_const.mul hsol.2.2.2.2.1)
  have ha := matching_endpoint_continuous hn hc hΛ
  have hneg (p : ℝ × ℝ) (hp : p ∈ P) : p.2 < 0 :=
    ((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp).2.2.2
  have hPQ : Q ∩ {p | p.2 < 0}=P := by
    ext p
    constructor
    · rintro ⟨hp | hp,hV⟩
      · exact hp
      · exact False.elim ((not_lt_of_ge hp.2.2.ge) hV)
    · exact fun hp => ⟨Or.inl hp,hneg p hp⟩
  have hjet : ContinuousOn ((partialV P)^[3] J) P := by
    exact (contDiffOn_partialV (n:=1) (contDiffOn_partialV (n:=2)
      (contDiffOn_partialV (n:=3) hJ hsol.2.1) hsol.2.1) hsol.2.1).continuousOn
  have hmap : MapsTo (fun p : ℝ × ℝ => (a p.2,p.2)) P P := by
    intro p hp
    have H := regionIIV_horizontal hn hc hΛ hp
    exact H.2 _ ⟨H.1,le_rfl⟩
  have htraceC : ContinuousOn (fun p => (partialV P)^[3] J (a p.2,p.2))
      (Q ∩ {p | p.2 < 0}) := by
    rw [hPQ]
    exact hjet.comp ((ha.1.comp continuous_snd).prodMk continuous_snd).continuousOn hmap
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨T0,hT0,eT0,zT0⟩ := vanishing_trace_extension hT (by linarith : 0 < (n:ℝ)-2)
    (Q:=Q) (by
      intro p hp
      rcases hp with hp | hp
      · exact (hneg p hp).le
      · exact hp.2.2.le) htraceC (by
        intro p hp hV
        apply htrace
        change p ∈ P
        rw [← hPQ]
        exact ⟨hp,hV⟩)
  exact ⟨T0,hT0,fun p hp => eT0 (by rw [hPQ]; exact hp),
    fun p hp => zT0 p (Or.inr hp) hp.2.2⟩

/-- Actual-source matching-curve bound and joint zero extension for graph
node P:main-proposition-region-ii#dV3-lapse-cancellation (arXiv v1 L.1866--1813).
U,T precede both canonical signs, time, fields and point. All RI errors and
source regularity are proved internally; standing A remains universal. -/
theorem lapseThird_combined_trace (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ T > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω r φ →
      let P := regionIIV n c Λ uIn
      let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      (∀ p ∈ P, |(partialV P)^[3] (fun q => Real.log (O q)+2*c*Φ q)
        (uCurve c Λ (-|p.2|^(2*n)),p.2)| ≤ T*|p.2|^((n:ℝ)-2)) ∧
      ∃ T₀ : ℝ × ℝ → ℝ, ContinuousOn T₀ (P ∪ coneC0Minus uIn) ∧
        EqOn T₀ (fun p => (partialV P)^[3] (fun q => Real.log (O q)+2*c*Φ q)
          (uCurve c Λ (-|p.2|^(2*n)),p.2)) P ∧ ∀ p ∈ coneC0Minus uIn, T₀ p=0 := by
  let q := (2*(n:ℝ)-1)/(2*n)
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 ≤ q := by dsimp [q]; exact div_nonneg (by linarith) (by positivity)
  let cp := Real.sqrt q
  have hp : cp^2 = (2*(n:ℝ)-1)/(2*n) := Real.sq_sqrt hq
  have hm : (-cp)^2 = (2*(n:ℝ)-1)/(2*n) := by simpa only [neg_sq] using hp
  obtain ⟨UP,hUP,TP,hTP,HP⟩ := lapseThird_combined_trace_fixedC n hn Λ hΛ A hA cp hp
  obtain ⟨UN,hUN,TN,hTN,HN⟩ := lapseThird_combined_trace_fixedC n hn Λ hΛ A hA (-cp) hm
  obtain ⟨US,hUS,HS⟩ := sourceSmooth_of_centerData n hn Λ hΛ
  let U := min US (min UP UN)
  let T := max TP TN
  have hT : 0 < T := hTP.trans_le (le_max_left _ _)
  refine ⟨U,lt_min hUS (lt_min hUP hUN),T,hT,?_⟩
  intro c hc uIn huIn Ω r φ D hSol hData hCurve P O Φ
  have huS : uIn ∈ Ico (-US) 0 := ⟨by linarith [huIn.1,min_le_left US (min UP UN)],huIn.2⟩
  have huP : uIn ∈ Ico (-UP) 0 := ⟨by linarith [huIn.1,min_le_right US (min UP UN),min_le_left UP UN],huIn.2⟩
  have huN : uIn ∈ Ico (-UN) 0 := ⟨by linarith [huIn.1,min_le_right US (min UP UN),min_le_right UP UN],huIn.2⟩
  have HB : ∀ p ∈ P, |(partialV P)^[3] (fun q => Real.log (O q)+2*c*Φ q)
      (uCurve c Λ (-|p.2|^(2*n)),p.2)| ≤ T*|p.2|^((n:ℝ)-2) := by
    have hs : c=cp ∨ c= -cp := (sq_eq_sq_iff_eq_or_eq_neg).mp (hc.trans hp.symm)
    rcases hs with rfl | rfl
    · intro p hpP
      exact (HP uIn huP Ω r φ hSol hData hCurve p hpP).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · intro p hpP
      exact (HN uIn huN Ω r φ hSol hData hCurve p hpP).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have Hs := HS c hc uIn huS Ω r φ hSol hData
  have h4 := RiiOwnerC.solution_all_orders hSol Hs.2 4 (by norm_num)
  have hsub : regionII c Λ uIn ⊆ D := by
    change regionII c Λ uIn ⊆ {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
    rw [Hs.1]
    exact subset_union_right
  have hRII := Model2.isDoubleNullSolution_mono h4 hsub
    (Phias301.regionII_uniqueDiffOn (Phia285.canonicalParameter_bounds hn hc).2.2 hΛ)
  have hP := regionII_source_chart_solution (by omega : 1 ≤ n) 4 hRII
  exact ⟨HB,combinedTrace_extension hn hc hΛ hT.le hP HB⟩

end CriticalCollapse.B0ChainARecovery.Prio3
