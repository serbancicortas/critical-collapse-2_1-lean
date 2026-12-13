module

public import CriticalCollapse.Proofs.Prio15.RegionILapse
public import CriticalCollapse.Proofs.RiiOwnerB.CenterRestriction
public import CriticalCollapse.Proofs.B0ChainA.CurveSolution

@[expose] public section

namespace CriticalCollapse.Prio15
open Set Filter Topology B0 B0x287 Elem DoubleNull Riabc272 Ri211
open scoped ContDiff

/-- Analytic source bridge for Graph node GT-35: a global mixed-chart C3 solution with the actual smooth,
centre-normalized paper pullback has all four SOL centre clauses, including
zero mass. The centre Jacobian and mass are proved, not assumed. -/
theorem gt35_sourceDatum {n : ℕ} (hn : 4 ≤ n) {Λ uIn V0 : ℝ}
    (huIn : uIn < 0) (hV0 : 0 < V0) {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ)
    (hpaper : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (b0D uIn)
      (paperLapse n Ω2) (fun p => r (toUV n p)) (fun p => φ (toUV n p)))
    (hdata : HasCenterData (b0D uIn) (phiCenterLog (b0c n))
      (paperLapse n Ω2) (fun p => r (toUV n p)) (fun p => φ (toUV n p))) :
    IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
    (∀ k : ℕ,
      ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
      ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
      ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
    ∀ u ∈ Ico uIn 0,
      r (u, b0VGamma n u) = 0 ∧
      hawkingMass Λ (b0P n uIn V0) Ω2 r (u, b0VGamma n u) = 0 ∧
      φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
      partialV (b0P n uIn V0) r (u, b0VGamma n u) /
        (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2 := by
  refine ⟨hsol,?_,?_⟩
  · intro k
    have H := hpaper (max 2 k) (le_max_left _ _)
    exact ⟨H.2.2.1.of_le (by exact_mod_cast le_max_right 2 k),
      H.2.2.2.1.of_le (by exact_mod_cast (show k ≤ max 2 k + 1 by omega)),
      H.2.2.2.2.1.of_le (by exact_mod_cast le_max_right 2 k)⟩
  · intro u hu
    let I := Ico uIn 0
    let P := b0P n uIn V0
    let Γ := fun s : ℝ => (s,b0VGamma n s)
    let J := 2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)
    let d := deriv (b0VGamma n) u
    have hpu : (u,u) ∈ b0D uIn := ⟨hu.1,le_rfl,hu.2⟩
    have hraw := hdata.2 (u,u) hpu rfl
    have hr0 : r (Γ u) = 0 := (hdata.1 (u,u) hpu).2.mpr rfl
    have hφ : φ (Γ u) = -b0c n * Real.log (-u) := hraw.2.1
    obtain ⟨hJ,hd,hJd⟩ := CovRootA.centreChartJacobian hn hu.2
    change 0 < J at hJ
    change J * d = 1 at hJd
    have hV := (B0ChainB.paperChart_solutionAndPartialV hn huIn hV0 hsol).2 (u,u) hpu
    have hquot : partialV P r (Γ u) / J = 1/2 := hV.symm.trans hraw.1
    have hrv : partialV P r (Γ u) = J/2 := by
      have H := (div_eq_iff hJ.ne').mp hquot
      linarith
    have hO : Ω2 (Γ u) = J := by
      have H : Ω2 (Γ u) / J = 1 := hraw.2.2.2.2.1
      exact (div_eq_one_iff_eq hJ.ne').mp H
    have hmaps : MapsTo Γ I P := fun s hs =>
      ⟨hs.1,hs.2,le_rfl,(b0Vchart_neg (n := n) hs.2).le.trans hV0.le⟩
    have hΓ : HasDerivWithinAt Γ ((1 : ℝ),d) I u :=
      (hasDerivWithinAt_id _ _).prodMk hd.hasDerivWithinAt
    have hcomp := (hsol.2.2.2.1.differentiableOn (by norm_num) _ (hmaps hu)).hasFDerivWithinAt.comp_hasDerivWithinAt
      u hΓ hmaps
    have hzero : HasDerivWithinAt (fun s => r (Γ s)) 0 I u :=
      (hasDerivWithinAt_const _ _ (0 : ℝ)).congr
        (fun s hs => (hdata.1 (s,s) ⟨hs.1,le_rfl,hs.2⟩).2.mpr rfl) hr0
    have hsum := (uniqueDiffOn_Ico uIn 0 u hu).eq_deriv _ hcomp hzero
    have hlin : fderivWithin ℝ r P (Γ u) (1,d) =
        partialU P r (Γ u) + d * partialV P r (Γ u) := by
      rw [show ((1 : ℝ),d) = (1,0) + d • ((0 : ℝ),1) by ext <;> simp]
      simp only [map_add,map_smul,smul_eq_mul,partialU,partialV]
    rw [hlin,hrv] at hsum
    have hru : partialU P r (Γ u) = -(1/2) := by nlinarith [hJd]
    refine ⟨hr0,?_,hφ,hquot⟩
    change hawkingMass Λ P Ω2 r (Γ u) = 0
    unfold hawkingMass
    rw [hr0,hrv,hru,hO]
    field_simp
    ring

/-- Analytic source bridge for Graph node GT-35: restrict the whole smooth
paper solution and its complete centre datum to Region I, retaining all
clauses of B0-IN31 for the same fields and proving the centre mass clause. -/
theorem gt35_regionIData {n : ℕ} (hn : 4 ≤ n) {Λ uIn : ℝ}
    (hΛ : Λ < 0) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (b0c n ^ 2) (b0K n Λ))
    {O R Φ : ℝ × ℝ → ℝ}
    (hpaper : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (b0D uIn) O R Φ)
    (hdata : HasCenterData (b0D uIn) (phiCenterLog (b0c n)) O R Φ) :
    let RI := B0.regionI n Λ uIn
    (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ RI O R Φ) ∧
    ContDiffOn ℝ ∞ O RI ∧ ContDiffOn ℝ ∞ R RI ∧ ContDiffOn ℝ ∞ Φ RI ∧
    HasCenterData RI (phiCenterLog (b0c n)) O R Φ ∧
    (∀ t ∈ Ico uIn 0, (t,t) ∈ RI) ∧
    (∀ p ∈ RI, p.1 = p.2 → partialU RI R p = -(1/2) ∧ hawkingMass Λ RI O R p = 0) := by
  intro RI
  have hc := (b0Par_c_sq_mem n hn).2 (b0Par_c_sq_mem n hn).1
  have hK : 0 < b0K n Λ := b0K_pos n hΛ
  have hreg : RI = regionK (b0c n ^ 2) (b0K n Λ) uIn := by
    dsimp only [RI]
    rw [B0in286.b0RegionI_eq_regionI hn,Ria279.regionI_eq_regionK (by linarith [hc.1])]
    rfl
  have hP1 := riaBc_threshold_p1 hΛ hc.1 hc.2 hK huIn hcut
  have hud : UniqueDiffOn ℝ RI := by
    rw [hreg]
    exact Riabc272.riaBc_region_uniqueDiff (sq_nonneg _) hK huIn hP1
  have hsub : RI ⊆ b0D uIn := by
    intro p hp
    rw [hreg] at hp
    exact ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt
      (neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)))⟩
  have H : ∀ k, 2 ≤ k → IsDoubleNullSolution k Λ RI O R Φ := fun k hk =>
    Model2.isDoubleNullSolution_mono (hpaper k hk) hsub hud
  have hd := RiiOwnerB.centerData_restrict (hpaper 2 le_rfl) hud hsub hdata
  refine ⟨H,?_,?_,?_,hd,?_,?_⟩
  · apply contDiffOn_infty.mpr
    intro k
    exact (H (max 2 k) (le_max_left _ _)).2.2.1.of_le (by exact_mod_cast le_max_right 2 k)
  · apply contDiffOn_infty.mpr
    intro k
    exact (H (max 2 k) (le_max_left _ _)).2.2.2.1.of_le
      (by exact_mod_cast (show k ≤ max 2 k + 1 by omega))
  · apply contDiffOn_infty.mpr
    intro k
    exact (H (max 2 k) (le_max_left _ _)).2.2.2.2.1.of_le (by exact_mod_cast le_max_right 2 k)
  · intro t ht
    rw [hreg]
    exact Riasm275.riaSg_diagonal_mem (sq_nonneg _) hK huIn hP1 ht
  · rw [hreg] at H hd ⊢
    exact B0in286.b0In31_centerGauge (sq_nonneg _) hK huIn hP1 (H 2 le_rfl) hd

end CriticalCollapse.Prio15
