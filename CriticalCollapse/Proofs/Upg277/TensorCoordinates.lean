module

public import CriticalCollapse.Proofs.Cxt273.AffineTrace

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull ZClass Finset
open _root_.CriticalCollapse.Inv

/-- Graph node C3-UPG(iv), tensor/coordinate comparison
(470–472,619–622): on the two source coordinates,
the full multilinear operator norm is at most 2^n times the largest
coordinate jet. This also applies to differences of top derivatives. -/
theorem c3Upg_multilinear_norm_le {n : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × ℝ) ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ w : Fin n → Fin 2, |M (fun i => coordDir (w i))| ≤ B) :
    ‖M‖ ≤ (2:ℝ)^n*B := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  let c : Fin n → Fin 2 → ℝ := fun i j => if j=0 then (v i).1 else (v i).2
  have hv : v = fun i => ∑ j : Fin 2, c i j • coordDir j := by
    funext i
    simp [Fin.sum_univ_two,c,coordDir]
  have hc : ∀ i j, |c i j| ≤ ‖v i‖ := by
    intro i j
    dsimp only [c]
    split
    · exact norm_fst_le (v i)
    · exact norm_snd_le (v i)
  have hm := M.map_sum (fun i j => c i j • coordDir j)
  rw [← hv] at hm
  simp only [M.map_smul_univ,smul_eq_mul] at hm
  rw [hm,Real.norm_eq_abs]
  calc |∑ w : Fin n → Fin 2, (∏ i, c i (w i))*M (fun i => coordDir (w i))|
      ≤ ∑ w : Fin n → Fin 2, |(∏ i, c i (w i))*M (fun i => coordDir (w i))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w : Fin n → Fin 2, (∏ i, ‖v i‖)*B := by
      apply sum_le_sum
      intro w _
      rw [abs_mul,abs_prod]
      exact mul_le_mul (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hc i (w i)))
        (hb w) (abs_nonneg _) (by positivity)
    _ = ((2:ℝ)^n*B)*∏ i, ‖v i‖ := by simp [nsmul_eq_mul]; ring

/-- Graph node C3-UPG(iv), weighted tensor/coordinate comparison
(470–472): a common nonnegative rho weight can
be kept outside the tensor norm, so both source seminorms use the
same factor 2^n. -/
theorem c3Upg_multilinear_norm_weighted_le {n : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × ℝ) ℝ) {B w : ℝ}
    (hB : 0 ≤ B) (hw : 0 ≤ w)
    (hb : ∀ d : Fin n → Fin 2, |M (fun i => coordDir (d i))| * w ≤ B) :
    ‖M‖*w ≤ (2:ℝ)^n*B := by
  have hh := c3Upg_multilinear_norm_le (w • M) hB (fun d => by
    simpa only [smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hw,mul_comm] using hb d)
  simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hw,mul_comm] using hh

end CriticalCollapse.Upg277
