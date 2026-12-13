module

public import CriticalCollapse.Proofs.Upg277.CentreMainBound
public import CriticalCollapse.Proofs.Upg277.TensorInputs

@[expose] public section
namespace CriticalCollapse.Upg277
open Set YClass GtCt14 Core239 Rho260 ReadyD179 Loc4 Loc4b Loc4Tame157 ZClass Rho254 Loc4D3
open _root_.CriticalCollapse.Inv

/-- Graph node C3-UPG(iv), numerical MAIN tensor conversion
(589–591,619–622): the exact-order source norm
controls the full within-domain tensor with factor 2^j. -/
theorem c3Upg_tensor_norm_le_orderNorm {j : ℕ} {S : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} (hc : IsCompact S) (hu : UniqueDiffOn ℝ S)
    (hf : ContDiffOn ℝ j f S) {x : ℝ × ℝ} (hx : x ∈ S) :
    ‖iteratedFDerivWithin ℝ j f S x‖ ≤ (2:ℝ)^j*fieldOrderNorm j S f := by
  apply c3Upg_multilinear_norm_le _ (fieldOrderNorm_nonneg _ _ _)
  exact fun d => abs_fieldPartial_le_orderNorm hc hu hf hx d

/-- Graph node C3-UPG(iv), actual MAIN low tensor caps
(603–608,619–622): the source trace ball and
MAIN uniqueness class imply all low tensor bounds. Their common
coefficient depends only on the second-order cap, alpha and Lambda;
no low tensor estimate is added to the root hypotheses. -/
theorem c3Upg_centreMain_low_tensors {Λ α M ρ c : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hα : 1/2 < α ∧ α < 1) (hM : 0 ≤ M) (hρ : 0 < ρ)
    (hF : F ∈ traceBall (α-1/2) (rhoC3Delta Λ α M ρ) (Inv216.ballRadius α (cE*M)) c)
    (hF3 : ContDiffOn ℝ 3 F (Icc 0 (rhoC3Delta Λ α M ρ)))
    (hFH : BddAbove (holderSet (α-1/2) (rhoC3Delta Λ α M ρ)
      (iteratedDerivWithin 3 F (Icc 0 (rhoC3Delta Λ α M ρ)))))
    (hX : X ∈ classUJ Λ F 0 (rhoC3Delta Λ α M ρ)) :
    let S := deltaJ 0 (rhoC3Delta Λ α M ρ)
    let B := 8*bigL2 Λ (Inv216.ballRadius α (cE*M))
    (∀ j, 1 ≤ j → j ≤ 3 → ∀ z ∈ S, ‖iteratedFDerivWithin ℝ j X.1 S z‖ ≤ B) ∧
    (∀ j, 1 ≤ j → j ≤ 2 → ∀ z ∈ S, ‖iteratedFDerivWithin ℝ j X.2.1 S z‖ ≤ B) ∧
    (∀ j, 1 ≤ j → j ≤ 2 → ∀ z ∈ S, ‖iteratedFDerivWithin ℝ j X.2.2 S z‖ ≤ B) := by
  dsimp only
  let δ := rhoC3Delta Λ α M ρ
  let K := Inv216.ballRadius α (cE*M)
  let κ := kappa2 0 δ F
  have hδ : 0 < δ := (rhoC3_constants_pos (Λ := Λ) hα hM hρ).2.2.1
  have hwidth := rhoC3_trace_width hα hM (le_rfl : δ ≤ rhoC3Delta Λ α M ρ) hF
  have hF3' : ContDiffOn ℝ 3 F (Icc 0 (0+δ)) := by simpa only [zero_add] using hF3
  have hFH' : holderSemi1 (α-1/2) (Icc 0 (0+δ))
      (iteratedDerivWithin 3 F (Icc 0 (0+δ))) < ⊤ := by
    simpa only [zero_add] using Inv216.holderSemi1_lt_top hFH
  have hball := C3tr221.c3xAp_mem_ball hΛ hα.1 hα.2 hδ hF3' hFH' hwidth.2.2 hX
  have hMF : 4*(1+|Λ|+fC2Norm 0 δ F^2) ≤ bigM2 Λ κ := by
    have hκ : fC2Norm 0 δ F ≤ κ := le_max_right _ _
    have h0 := fC2Norm_nonneg 0 δ F
    have hh : fC2Norm 0 δ F^2 ≤ κ^2 := by gcongr
    dsimp [bigM2]; linarith
  have hδ1 : δ ≤ min 1 (Real.sqrt (2*bigM2 Λ κ))⁻¹ := by
    have hh := hwidth.2.2
    unfold delta3X deltaH2 at hh
    exact le_min (hh.trans ((min_le_left _ _).trans (min_le_left _ _)))
      (hh.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))))
  have hlow := Loc4Inv163.lowOrder_of_ball hδ hΛ (hF3'.of_le (by norm_num)) hMF hδ1 hball
  have hL : bigM2 Λ κ+1 ≤ bigL2 Λ K := by
    have hh := Pers251.gtCtPersL_jOpen_bigM2_mono Λ
      (zero_le_one.trans (le_max_left _ _ : (1:ℝ) ≤ κ)) hwidth.1
    change bigM2 Λ κ+1 ≤ bigM2 Λ K+1
    change bigM2 Λ κ ≤ bigM2 Λ K at hh
    linarith only [hh]
  have hL0 : 0 ≤ bigL2 Λ K := by unfold bigL2 bigM2; positivity
  have bound {j k : ℕ} {f : ℝ × ℝ → ℝ} (hjk : j ≤ k) (hj3 : j ≤ 3)
      (hf : ContDiffOn ℝ k f (deltaJ 0 δ))
      (hl : fieldOrderNorm j (deltaJ 0 δ) f ≤ bigM2 Λ κ+1)
      {z : ℝ × ℝ} (hz : z ∈ deltaJ 0 δ) :
      ‖iteratedFDerivWithin ℝ j f (deltaJ 0 δ) z‖ ≤ 8*bigL2 Λ K := by
    calc _ ≤ (2:ℝ)^j*fieldOrderNorm j (deltaJ 0 δ) f :=
        c3Upg_tensor_norm_le_orderNorm (isCompact_deltaJ 0 δ) (uniqueDiffOn_deltaJ 0 hδ)
          (hf.of_le (by exact_mod_cast hjk)) hz
      _ ≤ (2:ℝ)^3*bigL2 Λ K := mul_le_mul
        (pow_le_pow_right₀ (by norm_num) hj3) (hl.trans hL) (fieldOrderNorm_nonneg _ _ _) (by positivity)
      _ = _ := by norm_num
  exact ⟨fun j _ hj z hz => bound hj hj hX.1 (hlow.1 j hj) hz,
    fun j _ hj z hz => bound hj (by omega) hX.2.1 (hlow.2.1 j hj) hz,
    fun j _ hj z hz => bound hj (by omega) hX.2.2.1 (hlow.2.2 j hj) hz⟩

end CriticalCollapse.Upg277
