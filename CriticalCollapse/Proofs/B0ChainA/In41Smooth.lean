module

public import CriticalCollapse.Proofs.B0ChainA.InteriorSelected
public import CriticalCollapse.Proofs.B0ChainA.FrozenRegions
public import CriticalCollapse.Proofs.RiiOwnerB.BootstrapClosure
public import CriticalCollapse.Proofs.RiiOwnerC.SourceChartReuse

@[expose] public section

namespace CriticalCollapse.B0ChainA

open Set B0 Elem
open scoped ContDiff

/-- Graph node B0-IN41, existence/matching clause IN41-a
(BRANCH-ZERO L.114-120): the actual smooth centre-data continuation
supplies both source regions and the exact lapse transformation. All five
equations hold at every finite order, including the curve and initial edge.
This clause-level producer does not assert IN41-b or IN41-c. -/
theorem b0In41_smooth_source (n : ℕ) (hn : 4 ≤ n)
    (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0,
    ∃ Ω r φ ΩV rV φV : ℝ × ℝ → ℝ,
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (b0D uIn) Ω r φ) ∧
      HasCenterData (b0D uIn) (phiCenterLog (b0c n)) Ω r φ ∧
      (ContDiffOn ℝ ∞ Ω (b0D uIn) ∧ ContDiffOn ℝ ∞ r (b0D uIn) ∧
        ContDiffOn ℝ ∞ φ (b0D uIn)) ∧
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (B0.regionI n Λ uIn) Ω r φ) ∧
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (B0.regionII n Λ uIn) Ω r φ) ∧
      (∀ k : ℕ, 2 ≤ k →
        IsDoubleNullSolution k Λ (toUV n '' B0.regionII n Λ uIn) ΩV rV φV) ∧
      (ContDiffOn ℝ ∞ ΩV (toUV n '' B0.regionII n Λ uIn) ∧
        ContDiffOn ℝ ∞ rV (toUV n '' B0.regionII n Λ uIn) ∧
        ContDiffOn ℝ ∞ φV (toUV n '' B0.regionII n Λ uIn)) ∧
      (∀ p ∈ B0.regionII n Λ uIn,
        ΩV (toUV n p) = 2*(n:ℝ)*|b0Vchart n p.2|^(2*(n:ℝ)-1)*Ω p ∧
        rV (toUV n p) = r p ∧ φV (toUV n p) = φ p) ∧
      (let X : Fin 3 → ℝ × ℝ → ℝ := ![φ,fun p => Real.log (Ω p),r]
       ∀ i, ∀ u ∈ Ico uIn 0,
         partialU (B0.regionI n Λ uIn) (X i) (u,b0vC n Λ u) =
           partialU (B0.regionII n Λ uIn) (X i) (u,b0vC n Λ u) ∧
         partialV (B0.regionI n Λ uIn) (X i) (u,b0vC n Λ u) =
           partialV (B0.regionII n Λ uIn) (X i) (u,b0vC n Λ u)) := by
  obtain ⟨A,hA,UB,hUB,C,hC,HB⟩ := RiiOwnerB.bootstrapClosureII n hn Λ hΛ
  obtain ⟨UP,hUP,_,HP⟩ := b0_source_cutoff n Λ hΛ
  refine ⟨min UB UP,lt_min hUB hUP,?_⟩
  intro uIn huIn
  have huB : uIn ∈ Ico (-UB) 0 :=
    ⟨by linarith [huIn.1,min_le_left UB UP],huIn.2⟩
  have huP : |uIn| ≤ UP := by
    rw [abs_of_neg huIn.2]
    linarith [huIn.1,min_le_right UB UP]
  have hP1 := HP uIn huP
  have hc : b0c n ^ 2 = (2*(n:ℝ)-1)/(2*n) := by
    rw [b0Par_c_sq n hn]
    have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    field_simp
  obtain ⟨hD,Ω,r,φ,hSol,hData,_,_,_,hSm,_⟩ :=
    HB (b0c n) hc uIn huB
  change b0D uIn = _ at hD
  have hRI := B0in286.b0RegionI_eq_regionI hn Λ uIn
  have hRII := hyp51_frozen_region hn Λ uIn
  rw [← hRI,← hRII] at hD
  have hID : B0.regionI n Λ uIn ⊆ b0D uIn := by
    rw [hD]; exact subset_union_left
  have hIID : B0.regionII n Λ uIn ⊆ b0D uIn := by
    rw [hD]; exact subset_union_right
  obtain ⟨hdI,hdII,_⟩ := glue_physical_domains hΛ huIn.2 hP1
  have hall := RiiOwnerC.solution_all_orders hSol hSm
  have hsolI := fun k hk => Model2.isDoubleNullSolution_mono (hall k hk) hID hdI.unique
  have hsolII := fun k hk => Model2.isDoubleNullSolution_mono (hall k hk) hIID hdII.unique
  let ΩV : ℝ × ℝ → ℝ := fun p =>
    (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω (Eiib299.chartW n p)
  let rV : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
  let φV : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
  have hsolV (k : ℕ) (hk : 2 ≤ k) :
      IsDoubleNullSolution k Λ (toUV n '' B0.regionII n Λ uIn) ΩV rV φV := by
    rw [(hyp51_frozen_chart hn Λ uIn).1]
    apply RiiOwnerB.regionII_source_chart_solution (by omega : 1 ≤ n) k
    simpa only [← hRII] using hsolII k hk
  have hSmV : ContDiffOn ℝ ∞ ΩV (toUV n '' B0.regionII n Λ uIn) ∧
      ContDiffOn ℝ ∞ rV (toUV n '' B0.regionII n Λ uIn) ∧
      ContDiffOn ℝ ∞ φV (toUV n '' B0.regionII n Λ uIn) := by
    refine ⟨contDiffOn_infty.mpr ?_,contDiffOn_infty.mpr ?_,contDiffOn_infty.mpr ?_⟩
    · intro k; exact (hsolV (max 2 k) (le_max_left _ _)).2.2.1.of_le
        (by exact_mod_cast le_max_right 2 k)
    · intro k; exact (hsolV (max 2 k) (le_max_left _ _)).2.2.2.1.of_le
        (by exact_mod_cast (show k ≤ max 2 k + 1 by omega))
    · intro k; exact (hsolV (max 2 k) (le_max_left _ _)).2.2.2.2.1.of_le
        (by exact_mod_cast le_max_right 2 k)
  refine ⟨Ω,r,φ,ΩV,rV,φV,hall,hData,hSm,hsolI,hsolII,hsolV,hSmV,?_,?_⟩
  · intro p hp
    have hinv : Eiib299.chartW n (toUV n p) = p := by
      simp only [Eiib299.chartW,toUV,show b0Vchart n p.2 = coordV n p.2 from rfl,
        SmallB151.negPow_coordV (by omega : 1 ≤ n) hp.2.2.2.le,Prod.mk.eta]
    change (2*(n:ℝ)*|b0Vchart n p.2|^(2*(n:ℝ)-1))*Ω (Eiib299.chartW n (toUV n p)) =
      _ ∧ r (Eiib299.chartW n (toUV n p)) = _ ∧ φ (Eiib299.chartW n (toUV n p)) = _
    rw [hinv]
    exact ⟨rfl,rfl,rfl⟩
  · intro X i u hu
    have hpI : (u,b0vC n Λ u) ∈ B0.regionI n Λ uIn :=
      ⟨hu.1,hu.2,(glue_curve_gap hΛ huIn.2 hP1 u hu).le,le_rfl⟩
    have hpII : (u,b0vC n Λ u) ∈ B0.regionII n Λ uIn :=
      ⟨hu.1,hu.2,le_rfl,b0vC_neg n hΛ hu.2⟩
    have hd : DifferentiableWithinAt ℝ (X i) (b0D uIn) (u,b0vC n Λ u) := by
      have hx : ContDiffOn ℝ 1 (X i) (b0D uIn) := by
        fin_cases i
        · exact hSm.2.2.of_le (by simp)
        · exact (hSm.1.of_le (by simp)).log (fun p hp => (hSol.2.2.2.2.2.1 p hp).ne')
        · exact hSm.2.1.of_le (by simp)
      exact hx.differentiableOn (by norm_num) _ (hID hpI)
    exact ⟨(Model2.partialU_subset hID hdI.unique hpI hd).trans
        (Model2.partialU_subset hIID hdII.unique hpII hd).symm,
      (Model2.partialV_subset hID hdI.unique hpI hd).trans
        (Model2.partialV_subset hIID hdII.unique hpII hd).symm⟩

end CriticalCollapse.B0ChainA
