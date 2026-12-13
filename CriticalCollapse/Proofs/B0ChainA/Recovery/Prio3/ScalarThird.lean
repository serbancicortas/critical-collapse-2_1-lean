module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.ScalarWeightedCurve
public import CriticalCollapse.Proofs.RiiOwnerC.ScalarReconstructionBounds

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3
open Set MeasureTheory Filter Topology RiiOwnerC RiiOwnerB

/-- Graph node P:main-proposition-region-ii#dV3-phi (arXiv v1 L.1839--1789).
Full conditional node export, with every matching-curve and correction
obligation proved internally on actual source fields. The sole open named
predecessor is RII-D3PHI, whose entire SOURCE_CONCLUSION is:
"The integral I3 has the stated three-term bound and extends continuously to C0-minus".
Both clauses, the literal I3 integral, and the uniform coefficient scope are
retained below. Standing A is universal, preceding all choices. -/
theorem dV3Phi_of_inputs (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A)
    (hRiiD3Phi :
      ∃ UI > 0, ∃ CI > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
        ∀ uIn ∈ Ico (-UI) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
        let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
        IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
        HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω r φ →
        let P := regionIIV n c Λ uIn
        let ρ : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
        let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
        let I3 := fun p : ℝ × ℝ => ∫ t in uCurve c Λ (-|p.2|^(2*n))..p.1,
          partialV P (partialV P (fun q => (1/(2*Real.sqrt (ρ q)))*
            partialV P ρ q*partialU P Φ q)) (t,p.2)
        (∀ p ∈ P, |I3 p| ≤ CI*(|p.1|^(3*c^2+7/2)+
          |p.2|^(2*(n:ℝ)-3)*|uCurve c Λ (-|p.2|^(2*n))|^(-1:ℝ)+
          |p.1|^(c^2+3/2)*|p.2|^((n:ℝ)-2)*|uCurve c Λ (-|p.2|^(2*n))|^(-1/2:ℝ))) ∧
        ∃ I : ℝ × ℝ → ℝ, ContinuousOn I (P ∪ coneC0Minus uIn) ∧ EqOn I I3 P) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω r φ →
      let P := regionIIV n c Λ uIn
      let ρ : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      (∀ p ∈ P,
        |partialV P (partialV P (fun q => Real.sqrt (ρ q)*partialV P Φ q))
          (uCurve c Λ (-|p.2|^(2*n)),p.2)| ≤ C*|p.2|^((n:ℝ)-3) ∧
        |Real.sqrt (ρ p)*partialV P (partialV P (partialV P Φ)) p| ≤
          C*(|p.1|^(3*c^2+7/2)+|p.2|^((n:ℝ)-3)+
            |p.2|^((n:ℝ)-2)*|uCurve c Λ (-|p.2|^(2*n))|^(-1/2:ℝ)*|p.1|^(c^2+3/2))) ∧
      ∃ F : ℝ × ℝ → ℝ, ContinuousOn F (P ∪ coneC0Minus uIn) ∧
        EqOn F (partialV P (partialV P (partialV P Φ))) P := by
  obtain ⟨UI,hUI,CI,hCI,HI⟩ := hRiiD3Phi
  obtain ⟨UT,hUT,CT,hCT,HT⟩ := scalarThird_weighted_curve n hn Λ hΛ A hA
  obtain ⟨UG,hUG,CG,hCG,HG⟩ := scalarThird_correction_of_centerData n hn Λ hΛ A hA
  obtain ⟨UC,hUC,C0,hC0,HC⟩ := sourceC0Contracts n hn Λ hΛ A hA
  obtain ⟨US,hUS,HS⟩ := sourceSmooth_of_centerData n hn Λ hΛ
  let K := Classical.choose (regionII_monomial_geometry n hn Λ hΛ)
  have hK : 0 < K := (Classical.choose_spec (regionII_monomial_geometry n hn Λ hΛ)).1
  let C := CT+(CT+CI+CG)*(1+(1+K)^(n:ℝ))
  have hC : 0 < C := by dsimp [C]; positivity
  have hTC : CT ≤ C := le_add_of_nonneg_right (by positivity)
  have hSC : (CT+CI+CG)*(1+(1+K)^(n:ℝ)) ≤ C := by dsimp [C]; linarith only [hCT]
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,UI,UT,UG,UC,US] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc uIn huIn Ω r φ D hSol hData hCurve P ρ Φ
  have hu1 : uIn ∈ Ico (-1:ℝ) 0 := ⟨by linarith [huIn.1,HU 1 (by simp)],huIn.2⟩
  have huI : uIn ∈ Ico (-UI) 0 := ⟨by linarith [huIn.1,HU UI (by simp)],huIn.2⟩
  have huT : uIn ∈ Ico (-UT) 0 := ⟨by linarith [huIn.1,HU UT (by simp)],huIn.2⟩
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1,HU UG (by simp)],huIn.2⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1,HU UC (by simp)],huIn.2⟩
  have huS : uIn ∈ Ico (-US) 0 := ⟨by linarith [huIn.1,HU US (by simp)],huIn.2⟩
  have Hi := HI c hc uIn huI Ω r φ hSol hData hCurve
  have Ht := HT c hc uIn huT Ω r φ hSol hData hCurve
  have Hg := HG c hc uIn huG Ω r φ hSol hData hCurve
  have Hc := (HC c hc uIn huC Ω r φ hSol hData hCurve).1
  have Hs := HS c hc uIn huS Ω r φ hSol hData
  have h4 := solution_all_orders hSol Hs.2 4 (by norm_num)
  have hsub : regionII c Λ uIn ⊆ D := by
    change regionII c Λ uIn ⊆ {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
    rw [Hs.1]
    exact subset_union_right
  have hne := (Phia285.canonicalParameter_bounds hn hc).2.2
  have hRII := Model2.isDoubleNullSolution_mono h4 hsub (Phias301.regionII_uniqueDiffOn hne hΛ)
  have hP := regionII_source_chart_solution (by omega : 1 ≤ n) 4 hRII
  have hgeom := (Classical.choose_spec (regionII_monomial_geometry n hn Λ hΛ)).2
  have hrpos : ∀ p ∈ P, 0 < ρ p := by
    intro p hp
    exact (mul_pos (inv_pos.mpr hC0) (hgeom c hc uIn hu1 p hp).1).trans_le (Hc.2.1 p hp).1.1
  have hrec (p : ℝ × ℝ) (hp : p ∈ P) := scalarThird_weighted_integral hP
    (regionIIV_calculus hn hc hΛ).2 hrpos
    (regionIIV_horizontal hn hc hΛ hp).1 (regionIIV_horizontal hn hc hΛ hp).2
  constructor
  · intro p hp
    refine ⟨(Ht.1 p hp).trans (mul_le_mul_of_nonneg_right hTC (by positivity)),?_⟩
    obtain ⟨hX,hX1,hY,hm,hmX,hcurve⟩ := hgeom c hc uIn hu1 p hp
    have H := scalarThird_reconstruction_bound (n:ℝ) (by exact_mod_cast hn)
      (K:=K) hX hX1 hY hm hmX hK hcurve hCT.le hCI.le hCG.le
      (hrec p hp) (Ht.1 p hp) (by simpa only [hc] using Hi.1 p hp)
      (by simpa only [hc] using Hg.1 p hp)
    simp only [← hc] at H
    apply H.trans
    have hh := mul_le_mul_of_nonneg_right hSC
      (show 0 ≤ |p.1|^(3*c^2+7/2)+|p.2|^((n:ℝ)-3)+
        |p.1|^(c^2+3/2)*|p.2|^((n:ℝ)-2)*|uCurve c Λ (-|p.2|^(2*n))|^(-1/2:ℝ) by positivity)
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hh
  · obtain ⟨T0,hT0,eT0,_⟩ := Ht.2
    obtain ⟨I0,hI0,eI0⟩ := Hi.2
    obtain ⟨G0,hG0,eG0⟩ := Hg.2
    obtain ⟨R0,U0,hR0,_,eR0,_,bR0⟩ := Hc.2.2
    have hRpos : ∀ p ∈ P ∪ coneC0Minus uIn, 0 < R0 p := by
      intro p hp
      rcases hp with hp | hp
      · rw [eR0 hp]; exact hrpos p hp
      · exact (mul_pos (inv_pos.mpr hC0) (abs_pos.mpr hp.2.1.ne)).trans_le (bR0 p hp).1.1
    have hsqrt := hR0.sqrt
    refine ⟨fun p => (T0 p-I0 p-G0 p)/Real.sqrt (R0 p),
      ((hT0.sub hI0).sub hG0).div hsqrt (fun p hp => (Real.sqrt_pos.mpr (hRpos p hp)).ne'),?_⟩
    intro p hp
    change (T0 p-I0 p-G0 p)/Real.sqrt (R0 p) = _
    rw [eT0 hp,eI0 hp,eG0 hp,eR0 hp]
    apply (div_eq_iff (Real.sqrt_pos.mpr (hrpos p hp)).ne').2
    have H := hrec p hp
    nlinarith only [H]

end CriticalCollapse.B0ChainARecovery.Prio3
