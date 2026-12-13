module

public import CriticalCollapse.Proofs.Upg277.MetricHolderBounds
public import CriticalCollapse.Proofs.Upg277.TensorSeminorms

@[expose] public section
namespace CriticalCollapse.Upg277
open Set ZClass Loc4b
open scoped ENNReal

/-- Graph node C3-UPG(iv), quantitative Holder composition in C3X-GC
(619–622): lower tensor caps and the two top
sup/Holder caps give an explicit tame composition bound. Its low
coefficient precedes every high cap. The formula applies at n=3
to the lapse composition and n=4 to the radius composition. -/
theorem c3Upg_composition_holder_tame {n : ℕ} (hn : 3 ≤ n)
    {S T : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → ℝ × ℝ}
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    (hcS : Convex ℝ S) (hcT : Convex ℝ T)
    (hf : ContDiffOn ℝ n f T) (hψ : ContDiffOn ℝ n ψ S) (hm : MapsTo ψ S T)
    {B D L β Uf Ug Hf Hg : ℝ}
    (hB : 1 ≤ B) (hD : 0 ≤ D) (hL : 0 ≤ L) (hβ : 0 ≤ β ∧ β ≤ 1)
    (hUf : 0 ≤ Uf) (hUg : 0 ≤ Ug) (hHf : 0 ≤ Hf) (hHg : 0 ≤ Hg)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, zDist x y ≤ D)
    (hLip : ∀ x ∈ S, ∀ y ∈ S, zDist (ψ x) (ψ y) ≤ L*zDist x y)
    (hFlow : ∀ j, 1 ≤ j → j < n → ∀ z ∈ T, ‖iteratedFDerivWithin ℝ j f T z‖ ≤ B)
    (hGlow : ∀ j, 1 ≤ j → j < n → ∀ z ∈ S, ‖iteratedFDerivWithin ℝ j ψ S z‖ ≤ B)
    (hFtop : ∀ z ∈ T, ‖iteratedFDerivWithin ℝ n f T z‖ ≤ Uf)
    (hGtop : ∀ z ∈ S, ‖iteratedFDerivWithin ℝ n ψ S z‖ ≤ Ug)
    (hFHolder : ∀ x ∈ T, ∀ y ∈ T,
      ‖iteratedFDerivWithin ℝ n f T x-iteratedFDerivWithin ℝ n f T y‖ ≤ Hf*zDist x y^β)
    (hGHolder : ∀ x ∈ S, ∀ y ∈ S,
      ‖iteratedFDerivWithin ℝ n ψ S x-iteratedFDerivWithin ℝ n ψ S y‖ ≤ Hg*zDist x y^β) :
    let E := D^(1-β)
    let b := B+B^2*E+B*E+1
    let A := b+Uf+Ug+B*(B+Uf)*E+(B+Ug)*E+Hf*L^β+Hg
    c3xHolderDerivativeSize n β S (f ∘ ψ) ≤
      ENNReal.ofReal ((Fintype.card (OrderedFinpartition n):ℝ)*((n:ℝ)+1)*b^n*A) := by
  dsimp only
  let E := D^(1-β)
  let b := B+B^2*E+B*E+1
  let A := b+Uf+Ug+B*(B+Uf)*E+(B+Ug)*E+Hf*L^β+Hg
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hLp : 0 ≤ L^β := Real.rpow_nonneg hL _
  have hB2E : 0 ≤ B^2*E := by positivity
  have hB1E : 0 ≤ B*E := by positivity
  have hBb : B ≤ b := by dsimp [b]; linarith
  have hb : 1 ≤ b := hB.trans hBb
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hB2b : B^2*E ≤ b := by dsimp [b]; linarith
  have hB1b : B*E ≤ b := by dsimp [b]; linarith
  have hpf : 0 ≤ B*(B+Uf)*E := by positivity
  have hpg : 0 ≤ (B+Ug)*E := by positivity
  have hph : 0 ≤ Hf*L^β := by positivity
  have hbA : b ≤ A := by dsimp [A]; linarith
  have hUfA : Uf ≤ A := by dsimp [A]; linarith
  have hUgA : Ug ≤ A := by dsimp [A]; linarith
  have hpfA : B*(B+Uf)*E ≤ A := by dsimp [A]; linarith
  have hpgA : (B+Ug)*E ≤ A := by dsimp [A]; linarith
  have hphA : Hf*L^β ≤ A := by dsimp [A]; linarith
  have hHgA : Hg ≤ A := by dsimp [A]; linarith
  apply c3Upg_holderSize_of_tensor_pairs hS (hf.comp hψ hm)
  intro x hx y hy
  let δ := zDist x y^β
  have hδ : 0 ≤ δ := Real.rpow_nonneg (zDist_nonneg _ _) _
  have hdist : ‖x-y‖ ≤ E*δ :=
    (c3Upg_norm_sub_le_zDist x y).trans (c3Upg_distance_le_holder
      (zDist_nonneg _ _) hD (hdiam x hx y hy) hβ.2)
  have hψLip : ‖ψ x-ψ y‖ ≤ B*‖x-y‖ := c3Upg_map_lipschitz_of_first_tensor hS hcS
    (hψ.of_le (by exact_mod_cast (show 1 ≤ n by omega)))
    (hGlow 1 le_rfl (by omega)) hx hy
  have hψdist : ‖ψ x-ψ y‖ ≤ B*(E*δ) :=
    hψLip.trans (mul_le_mul_of_nonneg_left hdist hB0)
  have lowerF (j : ℕ) (hj : 1 ≤ j) (hjn : j < n) :
      ‖iteratedFDerivWithin ℝ j f T (ψ x)-iteratedFDerivWithin ℝ j f T (ψ y)‖ ≤ B*(B+Uf)*E*δ := by
    have hnxt : ∀ z ∈ T, ‖iteratedFDerivWithin ℝ (j+1) f T z‖ ≤ B+Uf := by
      intro z hz
      by_cases he : j+1=n
      · rw [he]
        exact (hFtop z hz).trans (le_add_of_nonneg_left hB0)
      · exact (hFlow _ (by omega) (by omega) z hz).trans (le_add_of_nonneg_right hUf)
    have hh := c3Upg_tensor_increment_le hT hcT
      (hf.of_le (by exact_mod_cast (show j+1 ≤ n by omega))) hnxt (hm hx) (hm hy)
    calc _ ≤ (B+Uf)*(B*(E*δ)) := hh.trans (mul_le_mul_of_nonneg_left hψdist (by positivity))
      _ = _ := by ring
  have lowerG (j : ℕ) (hj : 1 ≤ j) (hjn : j < n) :
      ‖iteratedFDerivWithin ℝ j ψ S x-iteratedFDerivWithin ℝ j ψ S y‖ ≤ (B+Ug)*E*δ := by
    have hnxt : ∀ z ∈ S, ‖iteratedFDerivWithin ℝ (j+1) ψ S z‖ ≤ B+Ug := by
      intro z hz
      by_cases he : j+1=n
      · rw [he]
        exact (hGtop z hz).trans (le_add_of_nonneg_left hB0)
      · exact (hGlow _ (by omega) (by omega) z hz).trans (le_add_of_nonneg_right hUg)
    have hh := c3Upg_tensor_increment_le hS hcS
      (hψ.of_le (by exact_mod_cast (show j+1 ≤ n by omega))) hnxt hx hy
    exact hh.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ B+Ug))
  have firstF : ‖iteratedFDerivWithin ℝ 1 f T (ψ x)-iteratedFDerivWithin ℝ 1 f T (ψ y)‖ ≤ b*δ := by
    have hh := c3Upg_tensor_increment_le hT hcT
      (hf.of_le (by exact_mod_cast (show 2 ≤ n by omega))) (hFlow 2 (by omega) (by omega)) (hm hx) (hm hy)
    calc _ ≤ B*(B*(E*δ)) := hh.trans (mul_le_mul_of_nonneg_left hψdist hB0)
      _ = (B^2*E)*δ := by ring
      _ ≤ b*δ := mul_le_mul_of_nonneg_right hB2b hδ
  have firstG : ‖iteratedFDerivWithin ℝ 1 ψ S x-iteratedFDerivWithin ℝ 1 ψ S y‖ ≤ b*δ := by
    have hh := c3Upg_tensor_increment_le hS hcS
      (hψ.of_le (by exact_mod_cast (show 2 ≤ n by omega))) (hGlow 2 (by omega) (by omega)) hx hy
    calc _ ≤ B*(E*δ) := hh.trans (mul_le_mul_of_nonneg_left hdist hB0)
      _ = (B*E)*δ := by ring
      _ ≤ b*δ := mul_le_mul_of_nonneg_right hB1b hδ
  have allF (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) :
      ‖iteratedFDerivWithin ℝ j f T (ψ x)-iteratedFDerivWithin ℝ j f T (ψ y)‖ ≤ A*δ := by
    by_cases he : j=n
    · subst j
      calc
        _ ≤ Hf*(L*zDist x y)^β := (hFHolder _ (hm hx) _ (hm hy)).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zDist_nonneg _ _) (hLip x hx y hy) hβ.1) hHf)
        _ = (Hf*L^β)*δ := by rw [Real.mul_rpow hL (zDist_nonneg _ _)]; ring
        _ ≤ A*δ := mul_le_mul_of_nonneg_right hphA hδ
    · exact (lowerF j hj (by omega)).trans (mul_le_mul_of_nonneg_right hpfA hδ)
  have allG (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) :
      ‖iteratedFDerivWithin ℝ j ψ S x-iteratedFDerivWithin ℝ j ψ S y‖ ≤ A*δ := by
    by_cases he : j=n
    · subst j
      exact (hGHolder x hx y hy).trans (mul_le_mul_of_nonneg_right hHgA hδ)
    · exact (lowerG j hj (by omega)).trans (mul_le_mul_of_nonneg_right hpgA hδ)
  have hh := c3Upg_composition_tame_weighted hn hS hT hf hψ hm hx hy hb hbA
    (by norm_num : (0:ℝ) ≤ 1) hδ
    (fun j hj hjn => (hFlow j hj hjn _ (hm hx)).trans hBb)
    (fun j hj hjn => ⟨(hGlow j hj hjn x hx).trans hBb,(hGlow j hj hjn y hy).trans hBb⟩)
    ((hFtop _ (hm hx)).trans hUfA) ⟨(hGtop x hx).trans hUgA,(hGtop y hy).trans hUgA⟩
    (by simpa only [mul_one] using allF) (by simpa only [mul_one] using allG)
    (by simpa only [mul_one] using firstF) (by simpa only [mul_one] using firstG)
  simpa only [mul_one,mul_assoc,A,b,E,δ] using hh

end CriticalCollapse.Upg277
