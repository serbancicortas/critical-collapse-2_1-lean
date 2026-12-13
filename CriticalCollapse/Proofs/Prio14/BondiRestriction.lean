module

public import CriticalCollapse.Proofs.Prio14.ClosedSlopes
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

namespace CriticalCollapse.Prio14

open Set Filter DoubleNull Gt36 BdBondi MiscBGB
open scoped Topology

/-- Graph nodes S2-AT0-E and S2-K20 (BDFAM-CLOSE §§2.3, 2.6).
On a strip with unique derivatives and nonzero outgoing radius derivative,
the Bondi families, their outgoing slopes and the order-zero gamma-bar
agree with their values taken within the ambient solution domain. -/
theorem s2_bondiFamilies_restrict {D S : Set (ℝ × ℝ)} {Lambda : ℝ}
    {O r phi : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Lambda D O r phi)
    (hSub : S ⊆ D) (hS : UniqueDiffOn ℝ S)
    (hNonzero : ∀ p ∈ S, partialV S r p ≠ 0) :
    EqOn (bondiGammabar S r) (bondiGammabar D r) S ∧
      ∀ q : KFamily,
        EqOn (q.value S O r phi) (q.value D O r phi) S ∧
        EqOn (partialV S (q.value S O r phi)) (partialV D (q.value D O r phi)) S := by
  have hr4 : ContDiffOn ℝ 4 r D := hsol.2.2.2.1
  have hrD {p} (hp : p ∈ D) : DifferentiableWithinAt ℝ r D p :=
    differentiableWithinAt_of_contDiffOn hr4 (by norm_num) hp
  let T := D ∩ {p | partialV D r p ≠ 0}
  have hTD : T ⊆ D := inter_subset_left
  have hST : S ⊆ T := by
    intro p hp
    refine ⟨hSub hp, ?_⟩
    change partialV D r p ≠ 0
    rw [← Model2.partialV_subset hSub hS hp (hrD (hSub hp))]
    exact hNonzero p hp
  have hLocal {p} (hp : p ∈ T) : 𝓝[T] p = 𝓝[D] p := by
    have hv : ContinuousWithinAt (partialV D r) D p :=
      (contDiffOn_partialV (n := 3) hr4 hsol.2.1).continuousOn p hp.1
    have hNear : {p | partialV D r p ≠ 0} ∈ 𝓝[D] p := by
      exact hv.preimage_mem_nhdsWithin (isOpen_ne.mem_nhds hp.2)
    exact le_antisymm (nhdsWithin_mono _ hTD)
      (le_inf inf_le_left (Filter.le_principal_iff.mpr
        (inter_mem self_mem_nhdsWithin hNear)))
  have hT : UniqueDiffOn ℝ T :=
    fun p hp => (uniqueDiffWithinAt_congr (hLocal hp)).2 (hsol.2.1 p hp.1)
  have hSolT := Model2.isDoubleNullSolution_mono hsol hTD hT
  have hVloc (f : ℝ × ℝ → ℝ) : EqOn (partialV T f) (partialV D f) T :=
    fun p hp => by
      unfold partialV
      rw [fderivWithin_congr_set (nhdsWithin_eq_iff_eventuallyEqSet.mp (hLocal hp))]
  have hUloc (f : ℝ × ℝ → ℝ) : EqOn (partialU T f) (partialU D f) T :=
    fun p hp => by
      unfold partialU
      rw [fderivWithin_congr_set (nhdsWithin_eq_iff_eventuallyEqSet.mp (hLocal hp))]
  have hVeq {f g : ℝ × ℝ → ℝ} (h : EqOn f g T) :
      EqOn (partialV T f) (partialV D g) T :=
    fun p hp => (Calc.partialV_congr h hp).trans (hVloc g hp)
  have hVrad {f g : ℝ × ℝ → ℝ} (h : EqOn f g T) :
      EqOn (radial T r f) (radial D r g) T := by
    intro p hp
    simp only [radial, hVeq h hp, hVloc r hp]
  have hViter {f g : ℝ × ℝ → ℝ} (h : EqOn f g T) (k : ℕ) :
      EqOn ((radial T r)^[k] f) ((radial D r)^[k] g) T := by
    induction k with
    | zero => exact h
    | succ k ih =>
      simpa only [Function.iterate_succ_apply'] using hVrad ih
  have hGammaT : EqOn (bondiGamma T O r) (bondiGamma D O r) T :=
    fun p hp => by simp only [bondiGamma, hVloc r hp]
  have hBarT : EqOn (bondiGammabar T r) (bondiGammabar D r) T :=
    fun p hp => by simp only [bondiGammabar, hUloc r hp]
  have hFamilyT (q : KFamily) : EqOn (q.value T O r phi) (q.value D O r phi) T := by
    cases q with
    | gamma i => exact hViter hGammaT i.val
    | gammabar i => exact hViter hBarT (i.val + 1)
    | scalar i => exact hViter (fun _ _ => rfl) (i.val + 1)
    | radialNull => exact hVrad (hUloc phi)
  have hNonzeroT (p) (hp : p ∈ T) : partialV T r p ≠ 0 :=
    (hVloc r hp).trans_ne hp.2
  have hRadiusT : ContDiffOn ℝ 4 r T := hr4.mono hTD
  have hPhiT : ContDiffOn ℝ 3 phi T := hsol.2.2.2.2.1.mono hTD
  have hRadiusV : EqOn (partialV S r) (partialV T r) S :=
    fun p hp => Model2.partialV_subset hST hS hp ((hrD (hSub hp)).mono hTD)
  have hRadiusU : EqOn (partialU S r) (partialU T r) S :=
    fun p hp => Model2.partialU_subset hST hS hp ((hrD (hSub hp)).mono hTD)
  have hPhiU : EqOn (partialU S phi) (partialU T phi) S :=
    fun p hp => Model2.partialU_subset hST hS hp
      (differentiableWithinAt_of_contDiffOn hPhiT (by norm_num) (hST hp))
  have hCompareV {f g : ℝ × ℝ → ℝ} {k : ℕ∞}
      (h : EqOn f g S) (hg : ContDiffOn ℝ (k + 1) g T) :
      EqOn (partialV S f) (partialV T g) S :=
    fun p hp => (Calc.partialV_congr h hp).trans
      (Model2.partialV_subset hST hS hp
        (differentiableWithinAt_of_contDiffOn hg (by simp) (hST hp)))
  have hRad {f g : ℝ × ℝ → ℝ} {k : ℕ∞}
      (h : EqOn f g S) (hg : ContDiffOn ℝ (k + 1) g T) :
      EqOn (radial S r f) (radial T r g) S := by
    intro p hp
    simp only [radial, hCompareV h hg hp, hRadiusV hp]
  have hGamma : EqOn (bondiGamma S O r) (bondiGamma T O r) S :=
    fun p hp => by simp only [bondiGamma, hRadiusV hp]
  have hBar : EqOn (bondiGammabar S r) (bondiGammabar T r) S :=
    fun p hp => by simp only [bondiGammabar, hRadiusU hp]
  have hGamma3 : ContDiffOn ℝ 3 (bondiGamma T O r) T :=
    hSolT.2.2.1.div (contDiffOn_partialV (n := 3) hRadiusT hT) hNonzeroT
  have hBar3 : ContDiffOn ℝ 3 (bondiGammabar T r) T :=
    contDiffOn_const.mul (contDiffOn_partialU (n := 3) hRadiusT hT)
  have hFirst {f g : ℝ × ℝ → ℝ}
      (h : EqOn f g S) (hg : ContDiffOn ℝ 3 g T) :
      EqOn (radial S r f) (radial T r g) S :=
    hRad (k := 2) h hg
  have hSecond {f g : ℝ × ℝ → ℝ}
      (h : EqOn f g S) (hg : ContDiffOn ℝ 3 g T) :
      EqOn (radial S r (radial S r f)) (radial T r (radial T r g)) S :=
    hRad (k := 1) (hFirst h hg)
      (radial_contDiffOn (m := 2) hT (hRadiusT.of_le (by norm_num)) hg hNonzeroT)
  have hFamily (q : KFamily) : EqOn (q.value S O r phi) (q.value T O r phi) S := by
    cases q with
    | gamma i =>
      fin_cases i
      · exact hGamma
      · exact hFirst hGamma hGamma3
      · exact hSecond hGamma hGamma3
    | gammabar i =>
      fin_cases i
      · exact hFirst hBar hBar3
      · exact hSecond hBar hBar3
    | scalar i =>
      fin_cases i
      · exact hFirst (fun _ _ => rfl) hPhiT
      · exact hSecond (fun _ _ => rfl) hPhiT
    | radialNull => exact hRad (k := 1) hPhiU (contDiffOn_partialU (n := 2) hPhiT hT)
  refine ⟨hBar.trans (hBarT.mono hST), fun q => ⟨(hFamily q).trans ((hFamilyT q).mono hST), ?_⟩⟩
  exact (hCompareV (k := 0) (hFamily q) (kFamily_contDiffOn_one hSolT hNonzeroT q)).trans
    ((hVeq (hFamilyT q)).mono hST)

end CriticalCollapse.Prio14
