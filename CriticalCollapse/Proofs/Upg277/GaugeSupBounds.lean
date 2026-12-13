module

public import CriticalCollapse.Proofs.Upg277.CompositionTopBounds
public import CriticalCollapse.Proofs.Upg277.DiagonalTensorBounds

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4b ZClass Finset
open scoped ENNReal

/-- Graph node C3-UPG(iv), low tensors after an actual diagonal chart
(603–608): the lower field and chart jets give
one explicit cap on every transported tensor through order k<=3. -/
theorem c3Upg_fieldGauge_low_tensors {k : ℕ} (hk : k ≤ 3)
    {S T : Set (ℝ × ℝ)} {I : Set ℝ} {G : ℝ → ℝ} {f : ℝ × ℝ → ℝ} {K : ℝ}
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T) (hI : UniqueDiffOn ℝ I)
    (hK : 1 ≤ K) (hG : ContDiffOn ℝ k G I) (hf : ContDiffOn ℝ k f T)
    (hcoord : ∀ q ∈ S, q.2-q.1 ∈ I ∧ q.2+q.1 ∈ I)
    (hm : MapsTo (diagonalGaugeRhoT G) S T)
    (hFlow : ∀ j, 1 ≤ j → j ≤ k → ∀ z ∈ T, ‖iteratedFDerivWithin ℝ j f T z‖ ≤ K)
    (hGlow : ∀ j, 1 ≤ j → j ≤ k → ∀ z ∈ I, |iteratedDerivWithin j G I z| ≤ K) :
    ∀ j, 1 ≤ j → j ≤ k → ∀ z ∈ S,
      ‖iteratedFDerivWithin ℝ j (f ∘ diagonalGaugeRhoT G) S z‖ ≤
        ∑ i ∈ range 4, (Fintype.card (OrderedFinpartition i):ℝ)*(8*K)^(i+1) := by
  have hK0 := zero_le_one.trans hK
  have hB : 1 ≤ 8*K := by linarith only [hK]
  have hψ : ContDiffOn ℝ k (diagonalGaugeRhoT G) S := by
    have hp : ContDiffOn ℝ k (fun q : ℝ × ℝ => G (q.2+q.1)) S := hG.comp (by fun_prop) (fun q hq => (hcoord q hq).2)
    have hn : ContDiffOn ℝ k (fun q : ℝ × ℝ => G (q.2-q.1)) S := hG.comp (by fun_prop) (fun q hq => (hcoord q hq).1)
    exact ((hp.sub hn).div_const 2).prodMk ((hp.add hn).div_const 2)
  have hmaplow : ∀ j, 1 ≤ j → j ≤ k → ∀ z ∈ S,
      ‖iteratedFDerivWithin ℝ j (diagonalGaugeRhoT G) S z‖ ≤ 8*K := by
    intro j hj hjk z hz
    have hpow : (2:ℝ)^j ≤ 8 := by
      calc (2:ℝ)^j ≤ 2^3 := pow_le_pow_right₀ (by norm_num) (hjk.trans hk)
           _ = 8 := by norm_num
    exact (c3Upg_diagonal_tensor_norm_le hS hI hK0
      (hG.of_le (by exact_mod_cast hjk)) hcoord (hGlow j hj hjk) hz).trans
        (mul_le_mul_of_nonneg_right hpow hK0)
  intro j hj hjk z hz
  have hh := c3Upg_composition_norm_le hj hS hT
    (hf.of_le (by exact_mod_cast hjk)) (hψ.of_le (by exact_mod_cast hjk)) hm hB
    (fun i hi hij z hz => (hFlow i hi (hij.trans hjk) z hz).trans (by linarith only [hK]))
    (fun i hi hij => hmaplow i hi (hij.trans hjk)) hz
  exact hh.trans (single_le_sum (f := fun i => (Fintype.card (OrderedFinpartition i):ℝ)*(8*K)^(i+1)) (fun i _ => by positivity)
    (mem_range.mpr (show j < 4 by omega)))

/-- Graph node C3-UPG(iv), transported top tensor supremum
(603–608,619–622): orders three and four have
an affine supremum cap with a coefficient depending only on low jets
and the chart's fourth-jet coefficient. -/
theorem c3Upg_fieldGauge_top_tensor {n : ℕ} (hn : 3 ≤ n ∧ n ≤ 4)
    {S T : Set (ℝ × ℝ)} {I : Set ℝ} {G : ℝ → ℝ} {f : ℝ × ℝ → ℝ} {K U P : ℝ}
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T) (hI : UniqueDiffOn ℝ I)
    (hK : 1 ≤ K) (hU : 0 ≤ U) (hP : 0 ≤ P)
    (hG : ContDiffOn ℝ 4 G I) (hf : ContDiffOn ℝ n f T)
    (hcoord : ∀ q ∈ S, q.2-q.1 ∈ I ∧ q.2+q.1 ∈ I)
    (hm : MapsTo (diagonalGaugeRhoT G) S T)
    (hFlow : ∀ j, 1 ≤ j → j < n → ∀ z ∈ T, ‖iteratedFDerivWithin ℝ j f T z‖ ≤ K)
    (hGlow : ∀ j, 1 ≤ j → j ≤ 3 → ∀ z ∈ I, |iteratedDerivWithin j G I z| ≤ K)
    (hFtop : ∀ z ∈ T, ‖iteratedFDerivWithin ℝ n f T z‖ ≤ 16*P)
    (hGtop : ∀ z ∈ I, |iteratedDerivWithin 4 G I z| ≤ U*(1+P)) :
    ∀ z ∈ S, ‖iteratedFDerivWithin ℝ n (f ∘ diagonalGaugeRhoT G) S z‖ ≤
      (Fintype.card (OrderedFinpartition n):ℝ)*(8*K)^n*(8*K+16+16*U)*(1+P) := by
  let B := 8*K
  let A := (B+16+16*U)*(1+P)
  have hK0 := zero_le_one.trans hK
  have hB : 1 ≤ B := by dsimp [B]; linarith only [hK]
  have hBA : B ≤ A := by
    have h0 : B ≤ B+16+16*U := by linarith only [hU]
    have h1 : 0 ≤ B+16+16*U := (zero_le_one.trans hB).trans h0
    exact h0.trans (by simpa only [mul_one,A] using mul_le_mul_of_nonneg_left (show 1 ≤ 1+P by linarith only [hP]) h1)
  have hB0 := zero_le_one.trans hB
  have h16 : 16*P ≤ A := by
    calc 16*P ≤ 16*(1+P) := mul_le_mul_of_nonneg_left (by linarith only [hP]) (by norm_num)
         _ ≤ (B+16+16*U)*(1+P) := mul_le_mul_of_nonneg_right (by linarith only [hB0,hU]) (by positivity)
  have h16U : 16*(U*(1+P)) ≤ A := by
    calc 16*(U*(1+P))=(16*U)*(1+P) := by ring
         _ ≤ (B+16+16*U)*(1+P) := mul_le_mul_of_nonneg_right (by linarith only [hB0]) (by positivity)
  have hψ : ContDiffOn ℝ 4 (diagonalGaugeRhoT G) S := by
    have hp : ContDiffOn ℝ 4 (fun q : ℝ × ℝ => G (q.2+q.1)) S := hG.comp (by fun_prop) (fun q hq => (hcoord q hq).2)
    have hn : ContDiffOn ℝ 4 (fun q : ℝ × ℝ => G (q.2-q.1)) S := hG.comp (by fun_prop) (fun q hq => (hcoord q hq).1)
    exact ((hp.sub hn).div_const 2).prodMk ((hp.add hn).div_const 2)
  have hmaplow : ∀ j, 1 ≤ j → j ≤ 3 → ∀ z ∈ S,
      ‖iteratedFDerivWithin ℝ j (diagonalGaugeRhoT G) S z‖ ≤ B := by
    intro j hj hj3 z hz
    have hpow : (2:ℝ)^j ≤ 8 := by
      calc (2:ℝ)^j ≤ 2^3 := pow_le_pow_right₀ (by norm_num) hj3
           _ = 8 := by norm_num
    exact (c3Upg_diagonal_tensor_norm_le hS hI hK0 (hG.of_le (by exact_mod_cast (show j ≤ 4 by omega)))
      hcoord (hGlow j hj hj3) hz).trans (mul_le_mul_of_nonneg_right hpow hK0)
  intro z hz
  have hh := c3Upg_composition_top_norm_tame (by omega : 2 ≤ n) hS hT hf
    (hψ.of_le (by exact_mod_cast hn.2)) hm hB hBA
    (fun j hj hjn z hz => (hFlow j hj hjn z hz).trans (by dsimp [B]; linarith only [hK]))
    (fun j hj hjn => hmaplow j hj (by omega))
    (fun z hz => (hFtop z hz).trans h16)
    (fun z hz => by
      by_cases he : n=4
      · subst n
        exact (c3Upg_diagonal_tensor_norm_le hS hI (show 0 ≤ U*(1+P) by positivity) hG hcoord hGtop hz).trans
          (by simpa only [show (2:ℝ)^4=16 by norm_num] using h16U)
      · exact (hmaplow n (by omega) (by omega) z hz).trans hBA) hz
  simpa only [A,B,mul_assoc] using hh

end CriticalCollapse.Upg277
