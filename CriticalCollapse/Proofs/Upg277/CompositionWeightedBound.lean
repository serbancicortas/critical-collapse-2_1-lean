module

public import CriticalCollapse.Proofs.Upg277.CompositionHolderBound
public import CriticalCollapse.Proofs.Upg277.GaugeTensorInputs

@[expose] public section
namespace CriticalCollapse.Upg277
open Set ZClass
open scoped ENNReal

/-- Graph node C3-UPG(iv), quantitative scalar composition
(619–622): a low cap through order n for the
chart, its next jet, and the composed top tensor increment suffice
for a tame bound with any nonnegative source weight. This includes
both summands of the scalar Z seminorm. -/
theorem c3Upg_composition_pairs_of_top {n : ℕ} (hn : 3 ≤ n)
    {S T : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → ℝ × ℝ}
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    (hcS : Convex ℝ S) (hcT : Convex ℝ T)
    (hf : ContDiffOn ℝ n f T) (hψ : ContDiffOn ℝ (n+1 : ℕ) ψ S) (hm : MapsTo ψ S T)
    {B E Uf Ug H w d : ℝ} {x y : ℝ × ℝ}
    (hB : 1 ≤ B) (hE : 0 ≤ E) (hUf : 0 ≤ Uf) (hUg : 0 ≤ Ug) (hH : 0 ≤ H)
    (hw : 0 ≤ w) (hd : 0 ≤ d) (hx : x ∈ S) (hy : y ∈ S)
    (hdist : ‖x-y‖*w ≤ E*d)
    (hFlow : ∀ j, 1 ≤ j → j < n → ∀ z ∈ T, ‖iteratedFDerivWithin ℝ j f T z‖ ≤ B)
    (hGlow : ∀ j, 1 ≤ j → j ≤ n → ∀ z ∈ S, ‖iteratedFDerivWithin ℝ j ψ S z‖ ≤ B)
    (hFtop : ∀ z ∈ T, ‖iteratedFDerivWithin ℝ n f T z‖ ≤ Uf)
    (hGnext : ∀ z ∈ S, ‖iteratedFDerivWithin ℝ (n+1) ψ S z‖ ≤ Ug)
    (hFpair : ‖iteratedFDerivWithin ℝ n f T (ψ x)-iteratedFDerivWithin ℝ n f T (ψ y)‖*w ≤ H*d) :
    let b := B+B^2*E+B*E+1
    let A := b+Uf+Ug+B*(B+Uf)*E+(B+Ug)*E+H
    ‖iteratedFDerivWithin ℝ n (f ∘ ψ) S x-iteratedFDerivWithin ℝ n (f ∘ ψ) S y‖*w ≤
      (Fintype.card (OrderedFinpartition n):ℝ)*((n:ℝ)+1)*b^n*A*d := by
  dsimp only
  let b := B+B^2*E+B*E+1
  let A := b+Uf+Ug+B*(B+Uf)*E+(B+Ug)*E+H
  have hB0 := zero_le_one.trans hB
  have hB2E : 0 ≤ B^2*E := by positivity
  have hBE : 0 ≤ B*E := by positivity
  have hBU : 0 ≤ B*(B+Uf)*E := by positivity
  have hGU : 0 ≤ (B+Ug)*E := by positivity
  have hBb : B ≤ b := by dsimp [b]; linarith
  have hb : 1 ≤ b := hB.trans hBb
  have hbA : b ≤ A := by dsimp [A]; linarith
  have hUfA : Uf ≤ A := by dsimp [A]; linarith
  have hffA : B*(B+Uf)*E ≤ A := by dsimp [A]; linarith
  have hggA : (B+Ug)*E ≤ A := by dsimp [A]; linarith
  have hHA : H ≤ A := by dsimp [A]; linarith
  have hfb : B^2*E ≤ b := by dsimp [b]; linarith
  have hgb : B*E ≤ b := by dsimp [b]; linarith
  have hψn : ContDiffOn ℝ n ψ S := hψ.of_le (by exact_mod_cast Nat.le_succ n)
  have hψLip := c3Upg_map_lipschitz_of_first_tensor hS hcS
    (hψ.of_le (by exact_mod_cast (show 1 ≤ n+1 by omega))) (hGlow 1 le_rfl (by omega)) hx hy
  have hψdist : ‖ψ x-ψ y‖*w ≤ B*E*d := by
    calc _ ≤ (B*‖x-y‖)*w := mul_le_mul_of_nonneg_right hψLip hw
      _ = B*(‖x-y‖*w) := by ring
      _ ≤ B*(E*d) := mul_le_mul_of_nonneg_left hdist hB0
      _ = _ := by ring
  have lowerF (j : ℕ) (hj : 1 ≤ j) (hjn : j < n) :
      ‖iteratedFDerivWithin ℝ j f T (ψ x)-iteratedFDerivWithin ℝ j f T (ψ y)‖*w ≤ B*(B+Uf)*E*d := by
    have hnxt : ∀ z ∈ T, ‖iteratedFDerivWithin ℝ (j+1) f T z‖ ≤ B+Uf := by
      intro z hz
      by_cases he : j+1=n
      · rw [he]; exact (hFtop z hz).trans (le_add_of_nonneg_left hB0)
      · exact (hFlow _ (by omega) (by omega) z hz).trans (le_add_of_nonneg_right hUf)
    have hh := c3Upg_tensor_increment_le hT hcT
      (hf.of_le (by exact_mod_cast (show j+1 ≤ n by omega))) hnxt (hm hx) (hm hy)
    calc _ ≤ ((B+Uf)*‖ψ x-ψ y‖)*w := mul_le_mul_of_nonneg_right hh hw
      _ = (B+Uf)*(‖ψ x-ψ y‖*w) := by ring
      _ ≤ (B+Uf)*(B*E*d) := mul_le_mul_of_nonneg_left hψdist (by positivity)
      _ = _ := by ring
  have lowerG (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) :
      ‖iteratedFDerivWithin ℝ j ψ S x-iteratedFDerivWithin ℝ j ψ S y‖*w ≤ (B+Ug)*E*d := by
    have hnxt : ∀ z ∈ S, ‖iteratedFDerivWithin ℝ (j+1) ψ S z‖ ≤ B+Ug := by
      intro z hz
      by_cases he : j+1=n+1
      · rw [he]; exact (hGnext z hz).trans (le_add_of_nonneg_left hB0)
      · exact (hGlow _ (by omega) (by omega) z hz).trans (le_add_of_nonneg_right hUg)
    have hh := c3Upg_tensor_increment_le hS hcS
      (hψ.of_le (by exact_mod_cast (show j+1 ≤ n+1 by omega))) hnxt hx hy
    calc _ ≤ ((B+Ug)*‖x-y‖)*w := mul_le_mul_of_nonneg_right hh hw
      _ = (B+Ug)*(‖x-y‖*w) := by ring
      _ ≤ (B+Ug)*(E*d) := mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = _ := by ring
  have firstF : ‖iteratedFDerivWithin ℝ 1 f T (ψ x)-iteratedFDerivWithin ℝ 1 f T (ψ y)‖*w ≤ b*d := by
    have hh := c3Upg_tensor_increment_le hT hcT
      (hf.of_le (by exact_mod_cast (show 2 ≤ n by omega))) (hFlow 2 (by omega) (by omega)) (hm hx) (hm hy)
    calc _ ≤ (B*‖ψ x-ψ y‖)*w := mul_le_mul_of_nonneg_right hh hw
      _ = B*(‖ψ x-ψ y‖*w) := by ring
      _ ≤ B*(B*E*d) := mul_le_mul_of_nonneg_left hψdist hB0
      _ = (B^2*E)*d := by ring
      _ ≤ b*d := mul_le_mul_of_nonneg_right hfb hd
  have firstG : ‖iteratedFDerivWithin ℝ 1 ψ S x-iteratedFDerivWithin ℝ 1 ψ S y‖*w ≤ b*d := by
    have hh := c3Upg_tensor_increment_le hS hcS
      (hψ.of_le (by exact_mod_cast (show 2 ≤ n+1 by omega))) (hGlow 2 (by omega) (by omega)) hx hy
    calc _ ≤ (B*‖x-y‖)*w := mul_le_mul_of_nonneg_right hh hw
      _ = B*(‖x-y‖*w) := by ring
      _ ≤ B*(E*d) := mul_le_mul_of_nonneg_left hdist hB0
      _ = (B*E)*d := by ring
      _ ≤ b*d := mul_le_mul_of_nonneg_right hgb hd
  apply c3Upg_composition_tame_weighted hn hS hT hf hψn hm hx hy hb hbA hw hd
    (fun j hj hjn => (hFlow j hj hjn _ (hm hx)).trans hBb)
    (fun j hj hjn => ⟨(hGlow j hj hjn.le x hx).trans hBb,(hGlow j hj hjn.le y hy).trans hBb⟩)
    ((hFtop _ (hm hx)).trans hUfA)
    ⟨(hGlow n (by omega) le_rfl x hx).trans (hBb.trans hbA),
      (hGlow n (by omega) le_rfl y hy).trans (hBb.trans hbA)⟩
    (fun j hj hjn => ?_) (fun j hj hjn => (lowerG j hj hjn).trans (mul_le_mul_of_nonneg_right hggA hd)) firstF firstG
  by_cases he : j=n
  · subst j; exact hFpair.trans (mul_le_mul_of_nonneg_right hHA hd)
  · exact (lowerF j hj (by omega)).trans (mul_le_mul_of_nonneg_right hffA hd)

end CriticalCollapse.Upg277
