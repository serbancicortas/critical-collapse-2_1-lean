module

public import CriticalCollapse.Proofs.B0ChainA.H1ActualTrace
public import CriticalCollapse.Proofs.B0ChainA.ExtensionUniqueness

@[expose] public section

namespace CriticalCollapse.B0ChainA

open Set Filter Topology B0 Elem
open scoped ContDiff

/-- Graph node B0-HYP51#h1-threshold (BRANCH-ZERO L.284): construct the
actual smooth source solution and a scalar trace, then prove the uniform
logarithmic profile and the precise exponential-threshold comparison for
EVERY continuous extension of that same scalar. The constant and cutoff
precede uIn and all fields. No IN31, IN41, CONV, energy, ansatz or matching
premise remains. Extension uniqueness includes the initial endpoint. -/
theorem b0Hyp51H1_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ Cφ > 0, ∀ uIn ∈ Ico (-U) 0,
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (b0D uIn) Ω r φ) ∧
      HasCenterData (b0D uIn) (phiCenterLog (b0c n)) Ω r φ ∧
      (let RV := toUV n '' B0.regionII n Λ uIn
       let S := RV ∪ coneC0minus uIn
       let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
       (∃ F : ℝ × ℝ → ℝ, ContinuousOn F S ∧ EqOn F Φ RV) ∧
       ∀ F : ℝ × ℝ → ℝ, ContinuousOn F S → EqOn F Φ RV →
         ∀ u ∈ Ico uIn 0,
           |F (u,0)+b0c n*Real.log (-u)| ≤ Cφ ∧
           (|uIn| ≤ Real.exp (-2*Cφ/b0c n) →
             b0c n/2*|Real.log (-u)| ≤ |F (u,0)| ∧
             |F (u,0)| ≤ 3*b0c n/2*|Real.log (-u)|)) := by
  obtain ⟨A,hA,UB,hUB,C,hC,HB⟩ := RiiOwnerB.bootstrapClosureII n hn Λ hΛ
  obtain ⟨UH,hUH,Cφ,hCφ,HH⟩ := h1_actual_trace n hn Λ hΛ A hA
  refine ⟨min UB UH,lt_min hUB hUH,Cφ,hCφ,?_⟩
  intro uIn huIn
  have huB : uIn ∈ Ico (-UB) 0 :=
    ⟨by linarith [huIn.1,min_le_left UB UH],huIn.2⟩
  have huH : uIn ∈ Ico (-UH) 0 :=
    ⟨by linarith [huIn.1,min_le_right UB UH],huIn.2⟩
  have hc : b0c n^2 = (2*(n:ℝ)-1)/(2*n) := by
    rw [b0Par_c_sq n hn]
    have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    field_simp
  obtain ⟨_,Ω,r,φ,hSol,hData,_,_,hCurve,hSm,_⟩ := HB (b0c n) hc uIn huB
  obtain ⟨F₀,hF₀,eF₀,hB₀,hT₀⟩ := HH uIn huH Ω r φ hSol hData hCurve
  have hRV := (hyp51_frozen_chart hn Λ uIn).1
  have hS : toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn =
      regionIIV n (b0c n) Λ uIn ∪ coneC0Minus uIn := by
    rw [hRV,RiiOwnerC.b0Cone_eq_coneC0Minus]
  refine ⟨Ω,r,φ,RiiOwnerC.solution_all_orders hSol hSm,hData,?_⟩
  dsimp only
  refine ⟨⟨F₀,by simpa only [hS] using hF₀,by simpa only [hRV] using eF₀⟩,?_⟩
  intro F hF eF u hu
  have he : EqOn F F₀ (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn) := by
    apply reg41_extension_unique (by omega : 1 ≤ n) hΛ hF
      (by simpa only [hS] using hF₀)
    intro p hp
    exact (eF hp).trans ((eF₀ (hRV ▸ hp)).symm)
  have hpoint : (u,(0:ℝ)) ∈ toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn :=
    Or.inr ⟨hu.1,hu.2,rfl⟩
  rw [he hpoint]
  exact ⟨hB₀ (u,0) (Or.inr ⟨hu.1,hu.2,rfl⟩),hT₀ u hu⟩

/-- Graph node B0-HYP51#h1-threshold (BRANCH-ZERO L.284), universal
source form: the same parameter-only coefficient works for ANY global C2
centre-data source and ANY continuous extension of its scalar to the cone.
The full matching datum is derived from the landed Region I theorem;
neither a choice of source A nor a selected solution is a hypothesis. -/
theorem b0Hyp51H1_on_any_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ Cφ > 0, ∀ uIn ∈ Ico (-U) 0,
    ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (b0D uIn) Ω r φ →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n)) Ω r φ →
      let RV := toUV n '' B0.regionII n Λ uIn
      let S := RV ∪ coneC0minus uIn
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      (∃ F : ℝ × ℝ → ℝ, ContinuousOn F S ∧ EqOn F Φ RV) ∧
      ∀ F : ℝ × ℝ → ℝ, ContinuousOn F S → EqOn F Φ RV →
        ∀ u ∈ Ico uIn 0,
          |F (u,0)+b0c n*Real.log (-u)| ≤ Cφ ∧
          (|uIn| ≤ Real.exp (-2*Cφ/b0c n) →
            b0c n/2*|Real.log (-u)| ≤ |F (u,0)| ∧
            |F (u,0)| ≤ 3*b0c n/2*|Real.log (-u)|) := by
  have hc := (b0Par_c_sq_mem n hn).1
  obtain ⟨UD,hUD,A,hA,HD⟩ := Riid288.mainPropositionRegionII_dataOnCurveC_of_solution
    Λ hΛ (b0c n) (by linarith [hc.1]) hc.2
  obtain ⟨UH,hUH,Cφ,hCφ,HH⟩ := h1_actual_trace n hn Λ hΛ A hA
  obtain ⟨UP,hUP,_,HP⟩ := b0_source_cutoff n Λ hΛ
  refine ⟨min UP (min UD UH),lt_min hUP (lt_min hUD hUH),Cφ,hCφ,?_⟩
  intro uIn huIn Ω r φ hSol hData RV S Φ
  have huD : uIn ∈ Ico (-UD) 0 :=
    ⟨by linarith [huIn.1,min_le_right UP (min UD UH),min_le_left UD UH],huIn.2⟩
  have huH : uIn ∈ Ico (-UH) 0 :=
    ⟨by linarith [huIn.1,min_le_right UP (min UD UH),min_le_right UD UH],huIn.2⟩
  have huP : |uIn| ≤ UP := by
    rw [abs_of_neg huIn.2]
    linarith [huIn.1,min_le_left UP (min UD UH)]
  have hRI := B0in286.b0RegionI_eq_regionI hn Λ uIn
  have hID : B0.regionI n Λ uIn ⊆ b0D uIn := by
    intro p hp
    exact ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt (b0vC_neg n hΛ hp.2.1)⟩
  have hIU := (glue_physical_domains hΛ huIn.2 (HP uIn huP)).1.unique
  have hsI := Model2.isDoubleNullSolution_mono hSol hID hIU
  have hdI := RiiOwnerB.centerData_restrict hSol hIU hID hData
  rw [hRI] at hsI hdI
  have hCurve := HD uIn huD Ω r φ hsI hdI
  obtain ⟨F₀,hF₀,eF₀,hB₀,hT₀⟩ := HH uIn huH Ω r φ hSol hData hCurve
  have hRV := (hyp51_frozen_chart hn Λ uIn).1
  have hS : S = regionIIV n (b0c n) Λ uIn ∪ coneC0Minus uIn := by
    change toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn = _
    rw [hRV,RiiOwnerC.b0Cone_eq_coneC0Minus]
  refine ⟨⟨F₀,by simpa only [hS] using hF₀,by simpa only [RV,Φ,hRV] using eF₀⟩,?_⟩
  intro F hF eF u hu
  have he : EqOn F F₀ S := by
    apply reg41_extension_unique (by omega : 1 ≤ n) hΛ hF
      (by simpa only [S,RV,hRV,RiiOwnerC.b0Cone_eq_coneC0Minus] using hF₀)
    intro p hp
    exact (eF hp).trans ((eF₀ (hRV ▸ hp)).symm)
  rw [he (Or.inr ⟨hu.1,hu.2,rfl⟩)]
  exact ⟨hB₀ (u,0) (Or.inr ⟨hu.1,hu.2,rfl⟩),hT₀ u hu⟩

end CriticalCollapse.B0ChainA
