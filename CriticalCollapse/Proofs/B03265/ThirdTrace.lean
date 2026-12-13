module

public import CriticalCollapse.Proofs.B03265.ThirdCompact
public import CriticalCollapse.Proofs.Rho260.C3Estimates
public import CriticalCollapse.Proofs.Inv.INVp

@[expose] public section
namespace CriticalCollapse.B03265
open Set YClass Gt18L2 Core239 GtCt14 GtCore148 Loc4 Loc4b ReadyD179
open C3xCont212 Loc4Tame157 Loc4D3 ZClass
open _root_.CriticalCollapse.Inv

/-- Graph node C3-CT-MAIN/route-banach, invariance step
: the fourth derivative of the cone radius is
bounded by the fourth exact-order radius seminorm in the source chart. -/
theorem third_cone_top_bound {δ : ℝ} (hδ : 0 < δ) {r : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 4 r (deltaJ 0 δ)) :
    YClass.supNorm δ (iteratedDerivWithin 4 (fun v => r (v/2,v/2)) (Icc 0 δ)) ≤
      fieldOrderNorm 4 (deltaJ 0 δ) r := by
  apply Real.sSup_le _ (fieldOrderNorm_nonneg _ _ _)
  rintro z ⟨v,hv,rfl⟩
  have hmap : MapsTo (fun v : ℝ => ((v/2,v/2) : ℝ × ℝ)) (Icc 0 δ) (deltaJ 0 δ) :=
    fun _ hv => Inv216.cone_mem hv
  have hline : ∀ v : ℝ, HasDerivAt (fun v : ℝ => ((v/2,v/2) : ℝ × ℝ))
      (1/2,1/2) v := fun v => ((hasDerivAt_id v).div_const 2).prodMk
        ((hasDerivAt_id v).div_const 2)
  have h := iteratedDerivWithin_comp_affine (uniqueDiffOn_deltaJ 0 hδ) hr hline hδ hmap
    4 le_rfl v hv
  change iteratedDerivWithin 4 (fun v => r (v/2,v/2)) (Icc 0 δ) v = _ at h
  dsimp only
  rw [h,multilinear_halfDiag]
  apply abs_half_pow_sum_le
  intro d
  exact abs_fieldPartial_le_orderNorm (isCompact_deltaJ 0 δ) (uniqueDiffOn_deltaJ 0 hδ)
    hr (hmap hv) d

/-- Graph node C3-CT-MAIN/route-banach, invariance step
: the C³ cone-radius norm is at most H3=1+M_K,
using the already-proved A0 estimates, including at the endpoints. -/
theorem third_cone_lower_bound {δ B : ℝ} {ρ : ℝ → ℝ}
    (_hδ : 0 < δ) (hδ1 : δ ≤ 1) (hB : 0 ≤ B)
    (_hρ : ContDiffOn ℝ 3 ρ (Icc 0 δ))
    (hsub : ρ '' Icc 0 δ ⊆ Icc 0 (17/32*δ))
    (h1 : ∀ v ∈ Icc 0 δ, 15/32 ≤ derivWithin ρ (Icc 0 δ) v ∧
      derivWithin ρ (Icc 0 δ) v ≤ 17/32)
    (h2 : ∀ v ∈ Icc 0 δ, |iteratedDerivWithin 2 ρ (Icc 0 δ) v| ≤ 1/2)
    (h3 : ∀ v ∈ Icc 0 δ, |iteratedDerivWithin 3 ρ (Icc 0 δ) v| ≤ B) :
    ckNorm 3 δ ρ ≤ 1+B := by
  apply ckNorm_le (by linarith)
  intro j hj v hv
  interval_cases j
  · have h := hsub (mem_image_of_mem ρ hv)
    simp only [iteratedDerivWithin_zero,abs_of_nonneg h.1]
    linarith [h.2]
  · rw [iteratedDerivWithin_one,abs_of_nonneg (by linarith [(h1 v hv).1])]
    linarith [(h1 v hv).2]
  · linarith [h2 v hv]
  · linarith [h3 v hv]

/-- Graph node C3-CT-MAIN/route-banach, source-size comparison
(492): the third trace norm controls kappa3 and eta3
in the landed C3-X convention. -/
theorem third_trace_sizes {α δ R : ℝ} {F : ℝ → ℝ}
    (hR : 1 ≤ R) (hF : ContDiffOn ℝ 3 F (Icc 0 δ))
    (hH : BddAbove (holderSet (α-1/2) δ (iteratedDerivWithin 3 F (Icc 0 δ))))
    (hn : c3HolderNorm (α-1/2) δ F ≤ R) :
    kappa3 0 δ F ≤ R ∧ etaJ 0 δ α 3 F ≤ R := by
  have hck : ckNorm 3 δ F ≤ R := by
    unfold c3HolderNorm at hn
    linarith [Inv216.norm_two_nonneg_holder (γ := α-1/2) (δ := δ)
      (G := iteratedDerivWithin 3 F (Icc 0 δ))]
  have hflat (n : ℕ) (hn3 : n ≤ 3) :
      (Flat.flatIntervalCmNorm 0 δ n F).toReal ≤ ckNorm 3 δ F := by
    apply ENNReal.toReal_le_of_le_ofReal ckNorm_nonneg
    unfold Flat.flatIntervalCmNorm Flat.flatIntervalOrderSemi
    refine iSup_le fun j => iSup_le fun x => iSup_le fun hx => ?_
    simp only [zero_add] at hx ⊢
    exact ENNReal.ofReal_le_ofReal (abs_le_ckNorm hF (by omega) hx)
  have hη : etaJ 0 δ α 3 F ≤ holderSemi (α-1/2) δ
      (iteratedDerivWithin 3 F (Icc 0 δ)) := by
    unfold etaJ
    have h := Inv216.holderSemi1_le_ofReal hH
    simp only [zero_add] at h ⊢
    exact ENNReal.toReal_le_of_le_ofReal Inv216.norm_two_nonneg_holder h
  refine ⟨max_le (max_le hR ((hflat 2 (by omega)).trans hck))
    ((hflat 3 le_rfl).trans hck),?_⟩
  unfold c3HolderNorm at hn
  linarith [ckNorm_nonneg (k := 3) (ℓ := δ) (f := F)]

end CriticalCollapse.B03265
