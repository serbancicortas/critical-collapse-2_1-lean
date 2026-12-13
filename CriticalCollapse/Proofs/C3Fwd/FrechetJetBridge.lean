module

public import CriticalCollapse.Proofs.C3Fwd.JetErrorClosure
public import CriticalCollapse.Proofs.GtCt14d.NormBridge

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set GtCt14 _root_.CriticalCollapse.Inv

/-- P53G-CONV (P52-GAPS L268–270), finite-dimensional norm comparison.
All coordinate coefficients bound the full multilinear derivative. -/
theorem p53gConv_multilinear_coordinate_bound (j : ℕ)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ × ℝ) ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ d : Fin j → Fin 2, ‖A (fun i => coordDir (d i))‖ ≤ C) :
    ‖A‖ ≤ (2:ℝ)^j*C := by
  classical
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  let c : Fin j → Fin 2 → ℝ := fun i d => if d=0 then (v i).1 else (v i).2
  have hv : v=(fun i => ∑ d : Fin 2, c i d • coordDir d) := by
    funext i
    simp [c,Fin.sum_univ_two,coordDir]
  conv_lhs => rw [hv,A.map_sum]
  calc
    ‖∑ d : Fin j → Fin 2, A (fun i => c i (d i) • coordDir (d i))‖ ≤
        ∑ d : Fin j → Fin 2, ‖A (fun i => c i (d i) • coordDir (d i))‖ := norm_sum_le _ _
    _ ≤ ∑ _d : Fin j → Fin 2, C*∏ i, ‖v i‖ := by
      apply Finset.sum_le_sum
      intro d _hd
      rw [A.map_smul_univ,norm_smul,Real.norm_eq_abs,Finset.abs_prod]
      have hp : (∏ i, |c i (d i)|) ≤ ∏ i, ‖v i‖ := by
        apply Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
        intro i _hi
        dsimp only [c]
        split
        · simpa only [Real.norm_eq_abs] using norm_fst_le (v i)
        · simpa only [Real.norm_eq_abs] using norm_snd_le (v i)
      exact (mul_le_mul hp (hc d) (norm_nonneg _) (Finset.prod_nonneg (fun i _ => norm_nonneg _))).trans_eq (mul_comm _ _)
    _ = (2:ℝ)^j*C*∏ i, ‖v i‖ := by simp; ring

/-- P53G-CONV (P52-GAPS L268–270), all ordered coordinate errors give
the full Frechet jet error, including every boundary point. -/
theorem p53gConv_frechet_error_of_jetDist {D : Set (ℝ × ℝ)}
    (hD : UniqueDiffOn ℝ D) {n : ℕ} {f g : ℝ × ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ContDiffOn ℝ n f D) (hg : ContDiffOn ℝ n g D)
    (he : JetDist n D f g C) :
    ∀ j ≤ n, ∀ p ∈ D,
      ‖iteratedFDerivWithin ℝ j f D p-iteratedFDerivWithin ℝ j g D p‖ ≤ (2:ℝ)^n*C := by
  intro j hj p hp
  have cf : ContDiffOn ℝ j f D := hf.of_le (by exact_mod_cast hj)
  have cg : ContDiffOn ℝ j g D := hg.of_le (by exact_mod_cast hj)
  have hd := jetDist_sub hD cf cg (p53gConv_jet_order_le hj he)
  have hc := jetBound_fieldPartial hD (cf.sub cg) hd p hp
  have hb := p53gConv_multilinear_coordinate_bound j
    (iteratedFDerivWithin ℝ j (fun q => f q-g q) D p) hC
    (fun d => by simpa only [Real.norm_eq_abs,fieldPartial] using hc d)
  change ‖iteratedFDerivWithin ℝ j (f-g) D p‖ ≤ (2:ℝ)^j*C at hb
  rw [iteratedFDerivWithin_sub_apply (cf p hp) (cg p hp) hD hp] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hC)

end CriticalCollapse.C3Fwd
