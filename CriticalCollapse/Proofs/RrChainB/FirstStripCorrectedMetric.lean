module

public import CriticalCollapse.Proofs.RrChainB.Chart

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set

/-- Graph node RR-64-B1 (B1-C0), RR-64-B §3.5. Renormalizing the
outgoing coordinate and lapse preserves all three uniform metric
comparisons with the corrected outgoing weight. -/
theorem rr64B1_correctedMetric {H : ℝ → ℝ} {a b V U q m N Ω ν lo hi : ℝ}
    (hV : V ∈ Icc a b) (hb : b ≤ 0) (hH : ContinuousOn H (Icc a b))
    (hSmall : ∀ x ∈ Icc a b, |H x| ≤ Real.log 2)
    (hU : 0 < U) (hm : 0 ≤ 2*m-1) (hmN : m ≤ N) (hlo : 0 < lo) (hhi : 0 < hi) :
    let W := (|V|^(2*m-1)*U^(-q)+U^(2:ℝ))⁻¹
    let T := U^(q+2)+|V|^(2*m-1)
    (lo*W ≤ Ω/ν ∧ Ω/ν ≤ hi*W) →
    (lo*T ≤ ν ∧ ν ≤ hi*T) →
    (lo*U^q ≤ Ω ∧ Ω ≤ hi*U^q) →
    let X := renormalizedV H b V
    let J := Real.exp (-H V)
    let K := (2:ℝ)^(2*N)
    let Wcorr := (|X|^(2*m-1)*U^(-q)+U^(2:ℝ))⁻¹
    let Tcorr := U^(q+2)+|X|^(2*m-1)
    (lo/(2*K)*Wcorr ≤ (J*Ω)/(J*ν) ∧ (J*Ω)/(J*ν) ≤ (2*K)*hi*Wcorr) ∧
    (lo/(2*K)*Tcorr ≤ J*ν ∧ J*ν ≤ (2*K)*hi*Tcorr) ∧
    lo/(2*K)*U^q ≤ J*Ω ∧ J*Ω ≤ (2*K)*hi*U^q := by
  intro W T hγ hν hΩ X J K Wcorr Tcorr
  have hOne : 1 ≤ K := Real.one_le_rpow (by norm_num) (by linarith)
  have hK : 0 < K := zero_lt_one.trans_le hOne
  have hB : (2:ℝ)^(2*m-1) ≤ K :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hCo := rrF1ChDef_comparability hb hV hH hSmall
  have hXV : |X| ≤ 2*|V| := hCo.2
  have hVX : |V| ≤ 2*|X| := by have h := hCo.1; change (1/2:ℝ)*|V| ≤ |X| at h; linarith only [h]
  have hPower {x y : ℝ} (h : |x| ≤ 2*|y|) : |x|^(2*m-1) ≤ K*|y|^(2*m-1) := by
    calc
      _ ≤ (2*|y|)^(2*m-1) := Real.rpow_le_rpow (abs_nonneg x) h hm
      _ = (2:ℝ)^(2*m-1)*|y|^(2*m-1) := Real.mul_rpow (by norm_num) (abs_nonneg y)
      _ ≤ _ := mul_le_mul_of_nonneg_right hB (by positivity)
  have hS {x y : ℝ} (h : |x| ≤ 2*|y|) :
      U^(q+2)+|x|^(2*m-1) ≤ K*(U^(q+2)+|y|^(2*m-1)) := by
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left (by positivity) hOne) (hPower h)
  have hD {x y : ℝ} (h : |x| ≤ 2*|y|) :
      |x|^(2*m-1)*U^(-q)+U^(2:ℝ) ≤ K*(|y|^(2*m-1)*U^(-q)+U^(2:ℝ)) := by
    rw [mul_add,← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right (hPower h) (by positivity))
      (le_mul_of_one_le_left (by positivity) hOne)
  have hPos (x : ℝ) : 0 < |x|^(2*m-1)*U^(-q)+U^(2:ℝ) := by positivity
  have hInv {x y : ℝ} (h : |x| ≤ 2*|y|) :
      (|y|^(2*m-1)*U^(-q)+U^(2:ℝ))⁻¹ ≤ K*(|x|^(2*m-1)*U^(-q)+U^(2:ℝ))⁻¹ := by
    rw [← div_eq_mul_inv,inv_eq_one_div]
    apply (div_le_div_iff₀ (hPos y) (hPos x)).2
    simpa only [one_mul] using hD h
  have hJW : 0 < J := Real.exp_pos _
  obtain ⟨hJl,hJh⟩ := rrF1ChDef_jacobianBounds
    (show |-H V| ≤ Real.log 2 by simpa only [abs_neg] using hSmall _ hV)
  have hHalf : lo/(2*K)*K = lo/2 := by field_simp
  have hScale : lo/(2*K)*K ≤ lo := by rw [hHalf]; linarith only [hlo]
  have hTop : hi*K ≤ (2*K)*hi := by nlinarith only [mul_nonneg hhi.le hK.le]
  have hγlo : lo/(2*K)*Wcorr ≤ lo*W := by
    calc
      _ ≤ (lo/(2*K))*(K*W) := mul_le_mul_of_nonneg_left (hInv hVX) (by positivity)
      _ = (lo/(2*K)*K)*W := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hScale (by dsimp [W]; positivity)
  have hγhi : hi*W ≤ (2*K)*hi*Wcorr := by
    calc
      _ ≤ hi*(K*Wcorr) := mul_le_mul_of_nonneg_left (hInv hXV) hhi.le
      _ = (hi*K)*Wcorr := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hTop (by dsimp [Wcorr]; positivity)
  have hRlo : lo/(2*K)*Tcorr ≤ J*ν := by
    calc
      _ ≤ (lo/(2*K))*(K*T) := mul_le_mul_of_nonneg_left (hS hXV) (by positivity)
      _ = (1/2)*(lo*T) := by rw [← mul_assoc,hHalf]; ring
      _ ≤ _ := mul_le_mul hJl hν.1 (by dsimp [T]; positivity) hJW.le
  have hRhi : J*ν ≤ (2*K)*hi*Tcorr := by
    calc
      _ ≤ 2*(hi*T) := mul_le_mul hJh hν.2 ((mul_nonneg hlo.le (by dsimp [T]; positivity)).trans hν.1) (by norm_num)
      _ ≤ 2*(hi*(K*Tcorr)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hS hVX) hhi.le) (by norm_num)
      _ = _ := by ring
  have hLo : lo/(2*K) ≤ lo/2 := by
    have h := mul_le_mul_of_nonneg_left hOne (show 0 ≤ lo/(2*K) by positivity)
    rwa [mul_one,hHalf] at h
  have hHi : 2*hi ≤ (2*K)*hi := by
    nlinarith only [mul_le_mul_of_nonneg_right hOne hhi.le]
  rw [mul_div_mul_left _ _ hJW.ne']
  refine ⟨⟨hγlo.trans hγ.1,hγ.2.trans hγhi⟩,⟨hRlo,hRhi⟩,?_,?_⟩
  · calc
      _ ≤ (1/2)*(lo*U^q) := by
        rw [show (1/2:ℝ)*(lo*U^q) = lo/2*U^q by ring]
        exact mul_le_mul_of_nonneg_right hLo (by positivity)
      _ ≤ _ := mul_le_mul hJl hΩ.1 (by positivity) hJW.le
  · calc
      _ ≤ 2*(hi*U^q) := mul_le_mul hJh hΩ.2 ((mul_nonneg hlo.le (by positivity)).trans hΩ.1) (by norm_num)
      _ = (2*hi)*U^q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hHi (by positivity)

end CriticalCollapse.RrChainB
