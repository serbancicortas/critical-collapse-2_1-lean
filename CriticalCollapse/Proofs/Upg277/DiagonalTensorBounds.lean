module

public import CriticalCollapse.Proofs.Upg277.GaugeLiftHolder

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt Loc4b ZClass
open scoped ENNReal

/-- Graph node C3-UPG(iv), source coordinate-map norm
(470–472): the source null-to-rho-t linear map
has operator norm at most one in the ambient product norm. -/
theorem c3Upg_rhoTMapLinear_norm_le : ‖rhoTMapLinear‖ ≤ (1:ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  change max |(1/2:ℝ)*(z.2-z.1)| |(1/2:ℝ)*(z.2+z.1)| ≤ 1*max |z.1| |z.2|
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2),one_mul]
  have h1 := abs_sub z.2 z.1
  have h2 := abs_add_le z.2 z.1
  have ha : |z.1| ≤ max |z.1| |z.2| := le_max_left _ _
  have hb : |z.2| ≤ max |z.1| |z.2| := le_max_right _ _
  exact max_le (by linarith) (by linarith)

/-- Graph node C3-UPG(iv), two scalar tensors to the actual chart
: the null-to-rho-t map preserves the common
supremum cap on the two lifted tensors. -/
theorem c3Upg_rhoTMap_tensor_norm_le {n : ℕ}
    (p q : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × ℝ) ℝ) :
    ‖rhoTMapLinear.compContinuousMultilinearMap (p.prod q)‖ ≤ max ‖p‖ ‖q‖ := by
  exact (rhoTMapLinear.norm_compContinuousMultilinearMap_le _).trans
    ((mul_le_mul_of_nonneg_right c3Upg_rhoTMapLinear_norm_le (norm_nonneg _)).trans_eq
      (by rw [one_mul,ContinuousMultilinearMap.opNorm_prod]))

/-- Graph node C3-UPG(iv), actual diagonal-map tensor formula
: all within-domain tensors of the diagonal
chart are the null-to-rho-t map applied to the two lifted G tensors. -/
theorem c3Upg_diagonal_tensor_formula {n : ℕ} {S : Set (ℝ × ℝ)} {I : Set ℝ}
    {G : ℝ → ℝ} (hS : UniqueDiffOn ℝ S) (hG : ContDiffOn ℝ n G I)
    (hm : ∀ q ∈ S, q.2-q.1 ∈ I ∧ q.2+q.1 ∈ I)
    {x : ℝ × ℝ} (hx : x ∈ S) :
    iteratedFDerivWithin ℝ n (diagonalGaugeRhoT G) S x =
      rhoTMapLinear.compContinuousMultilinearMap
        ((iteratedFDerivWithin ℝ n (fun q : ℝ × ℝ => G (q.2-q.1)) S x).prod
          (iteratedFDerivWithin ℝ n (fun q : ℝ × ℝ => G (q.2+q.1)) S x)) := by
  have cm : ContDiffOn ℝ n (fun q : ℝ × ℝ => G (q.2-q.1)) S :=
    hG.comp (by fun_prop) (fun q hq => (hm q hq).1)
  have cp : ContDiffOn ℝ n (fun q : ℝ × ℝ => G (q.2+q.1)) S :=
    hG.comp (by fun_prop) (fun q hq => (hm q hq).2)
  have he : diagonalGaugeRhoT G = rhoTMapLinear ∘
      (fun q : ℝ × ℝ => (G (q.2-q.1),G (q.2+q.1))) := by
    funext q
    ext <;> simp [diagonalGaugeRhoT,rhoTMapLinear] <;> ring
  rw [he,rhoTMapLinear.iteratedFDerivWithin_comp_left ((cm.prodMk cp) x hx) hS hx le_rfl,
    iteratedFDerivWithin_prodMk (cm x hx) (cp x hx) hS hx le_rfl]

/-- Graph node C3-UPG(iv), actual diagonal-map jet cap
: the one-dimensional low G jets control the
actual two-dimensional map tensors, with explicit factor 2^n. -/
theorem c3Upg_diagonal_tensor_norm_le {n : ℕ} {S : Set (ℝ × ℝ)} {I : Set ℝ}
    {G : ℝ → ℝ} {B : ℝ} (hS : UniqueDiffOn ℝ S) (hI : UniqueDiffOn ℝ I)
    (hB : 0 ≤ B) (hG : ContDiffOn ℝ n G I)
    (hm : ∀ q ∈ S, q.2-q.1 ∈ I ∧ q.2+q.1 ∈ I)
    (hb : ∀ t ∈ I, |iteratedDerivWithin n G I t| ≤ B)
    {x : ℝ × ℝ} (hx : x ∈ S) :
    ‖iteratedFDerivWithin ℝ n (diagonalGaugeRhoT G) S x‖ ≤ (2:ℝ)^n*B := by
  rw [c3Upg_diagonal_tensor_formula hS hG hm hx]
  apply (c3Upg_rhoTMap_tensor_norm_le _ _).trans
  apply max_le
  · simpa only [neg_one_mul,sub_eq_add_neg] using c3Upg_lift_tensor_norm_le hS hI
      (by norm_num : |(-1:ℝ)| ≤ 1) hB (by simpa only [neg_one_mul,sub_eq_add_neg] using (fun q hq => (hm q hq).1)) hG hb hx
  · simpa only [one_mul] using c3Upg_lift_tensor_norm_le hS hI
      (by norm_num : |(1:ℝ)| ≤ 1) hB (by simpa using (fun q hq => (hm q hq).2)) hG hb hx

/-- Graph node C3-UPG(iv), actual diagonal-map top Holder cap
: the fourth chart Holder bound transfers to
the full diagonal-map tensor increment linearly. -/
theorem c3Upg_diagonal_tensor_holder_le {n : ℕ} {S : Set (ℝ × ℝ)} {I : Set ℝ}
    {G : ℝ → ℝ} {H β : ℝ} (hS : UniqueDiffOn ℝ S) (hI : UniqueDiffOn ℝ I)
    (hH : 0 ≤ H) (hβ : 0 ≤ β) (hG : ContDiffOn ℝ n G I)
    (hm : ∀ q ∈ S, q.2-q.1 ∈ I ∧ q.2+q.1 ∈ I)
    (hHol : holderSemi1 β I (iteratedDerivWithin n G I) ≤ ENNReal.ofReal H)
    {x y : ℝ × ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    ‖iteratedFDerivWithin ℝ n (diagonalGaugeRhoT G) S x-
      iteratedFDerivWithin ℝ n (diagonalGaugeRhoT G) S y‖ ≤ (2:ℝ)^n*(H*2^β)*zDist x y^β := by
  rw [c3Upg_diagonal_tensor_formula hS hG hm hx,c3Upg_diagonal_tensor_formula hS hG hm hy]
  have he (p q p' q' : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × ℝ) ℝ) :
      rhoTMapLinear.compContinuousMultilinearMap (p.prod q)-rhoTMapLinear.compContinuousMultilinearMap (p'.prod q') =
      rhoTMapLinear.compContinuousMultilinearMap ((p-p').prod (q-q')) := by
    apply ContinuousMultilinearMap.ext
    intro v
    change rhoTMapLinear (p v,q v)-rhoTMapLinear (p' v,q' v) =
      rhoTMapLinear (p v-p' v,q v-q' v)
    exact (rhoTMapLinear.map_sub _ _).symm
  rw [he]
  apply (c3Upg_rhoTMap_tensor_norm_le _ _).trans
  apply max_le
  · simpa only [neg_one_mul,sub_eq_add_neg] using c3Upg_lift_tensor_holder_le hS hI
      (by norm_num : |(-1:ℝ)| ≤ 1) hH hβ (by simpa only [neg_one_mul,sub_eq_add_neg] using (fun q hq => (hm q hq).1)) hG hHol hx hy
  · simpa only [one_mul] using c3Upg_lift_tensor_holder_le hS hI
      (by norm_num : |(1:ℝ)| ≤ 1) hH hβ (by simpa using (fun q hq => (hm q hq).2)) hG hHol hx hy

end CriticalCollapse.Upg277
