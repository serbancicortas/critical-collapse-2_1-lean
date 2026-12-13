module

public import CriticalCollapse.Proofs.Upg277.CompositionWeightedBound
public import CriticalCollapse.Proofs.Upg277.DiagonalTensorBounds

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4b ZClass
open scoped ENNReal

/-- Graph node C3-UPG(iv), quantitative C3X-GC scalar transport
(619–622): the actual diagonal chart transports
the full scalar third Z size with a bound affine in the source top
supremum, source Z size and chart fourth supremum. Low chart jets,
slopes and the finite chain fix every coefficient. -/
theorem c3Upg_scalarGauge_weighted_le
    {S T : Set (ℝ × ℝ)} {I I' : Set ℝ} {G Gi : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    {α c D K Uf Ug C : ℝ} {N : ℕ}
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    (hcS : Convex ℝ S) (hcT : Convex ℝ T) (hI : UniqueDiffOn ℝ I)
    (hα : 1/2 < α ∧ α < 1) (hc : 0 < c) (hD : 0 ≤ D) (hK : 1 ≤ K)
    (hUf : 0 ≤ Uf) (hUg : 0 ≤ Ug) (hC : 0 ≤ C)
    (hG : IsIncrDiffeoOn 4 G Gi I I')
    (hslope : ∀ z ∈ I, c ≤ derivWithin G I z ∧ derivWithin G I z ≤ c⁻¹)
    (hcoord : ∀ q ∈ S, q.2-q.1 ∈ I ∧ q.2+q.1 ∈ I)
    (hρ : ∀ q ∈ S, 0 ≤ q.1 ∧ q.1 ≤ D)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, zDist x y ≤ D)
    (hN : 2 ≤ c^2*(N:ℝ)) (hm : MapsTo (diagonalGaugeRhoT G) S T)
    (hf : ContDiffOn ℝ 3 f T)
    (hFlow : ∀ j, 1 ≤ j → j < 3 → ∀ z ∈ T, ‖iteratedFDerivWithin ℝ j f T z‖ ≤ K)
    (hGlow : ∀ j, 1 ≤ j → j ≤ 3 → ∀ z ∈ I, |iteratedDerivWithin j G I z| ≤ K)
    (hFtop : ∀ z ∈ T, ‖iteratedFDerivWithin ℝ 3 f T z‖ ≤ Uf)
    (hGtop : ∀ z ∈ I, |iteratedDerivWithin 4 G I z| ≤ Ug)
    (hTop : c3xWeightedDerivativeSize 3 α T f ≤ ENNReal.ofReal C) :
    let E := D^(1-(α-1/2))+D^(1-α)*D^(1/2:ℝ)
    let B := 8*K
    let b := B+B^2*E+B*E+1
    let H := 8*((c⁻¹)^(α-1/2)+Real.sqrt 2*(c⁻¹)^(1/2:ℝ)*N*(c⁻¹)^α)*C
    let A := b+Uf+16*Ug+B*(B+Uf)*E+(B+16*Ug)*E+H
    c3xWeightedDerivativeSize 3 α S (f ∘ diagonalGaugeRhoT G) ≤
      ENNReal.ofReal (2*(Fintype.card (OrderedFinpartition 3):ℝ)*4*b^3*A) := by
  dsimp only
  let E0 := D^(1-(α-1/2))
  let E1 := D^(1-α)*D^(1/2:ℝ)
  let E := E0+E1
  let B := 8*K
  let b := B+B^2*E+B*E+1
  let H := 8*((c⁻¹)^(α-1/2)+Real.sqrt 2*(c⁻¹)^(1/2:ℝ)*N*(c⁻¹)^α)*C
  let A := b+Uf+16*Ug+B*(B+Uf)*E+(B+16*Ug)*E+H
  let V := (Fintype.card (OrderedFinpartition 3):ℝ)*4*b^3*A
  have hE0 : 0 ≤ E0 := by dsimp [E0]; positivity
  have hE1 : 0 ≤ E1 := by dsimp [E1]; positivity
  have hE : 0 ≤ E := add_nonneg hE0 hE1
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hKB : K ≤ B := by dsimp [B]; linarith
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hψ : ContDiffOn ℝ 4 (diagonalGaugeRhoT G) S := by
    have hp : ContDiffOn ℝ 4 (fun q : ℝ × ℝ => G (q.2+q.1)) S := hG.contDiffOn.comp (by fun_prop) (fun q hq => (hcoord q hq).2)
    have hn : ContDiffOn ℝ 4 (fun q : ℝ × ℝ => G (q.2-q.1)) S := hG.contDiffOn.comp (by fun_prop) (fun q hq => (hcoord q hq).1)
    exact ((hp.sub hn).div_const 2).prodMk ((hp.add hn).div_const 2)
  have hmaplow : ∀ j, 1 ≤ j → j ≤ 3 → ∀ z ∈ S,
      ‖iteratedFDerivWithin ℝ j (diagonalGaugeRhoT G) S z‖ ≤ B := by
    intro j hj hj3 z hz
    have hpow : (2:ℝ)^j ≤ 8 := by
      calc (2:ℝ)^j ≤ 2^3 := pow_le_pow_right₀ (by norm_num) hj3
           _ = 8 := by norm_num
    exact (c3Upg_diagonal_tensor_norm_le hS hI (zero_le_one.trans hK)
      (hG.contDiffOn.of_le (by exact_mod_cast (show j ≤ 4 by omega))) hcoord (hGlow j hj hj3) hz).trans
        (mul_le_mul_of_nonneg_right hpow (zero_le_one.trans hK))
  have hmaptop : ∀ z ∈ S, ‖iteratedFDerivWithin ℝ 4 (diagonalGaugeRhoT G) S z‖ ≤ 16*Ug := by
    intro z hz
    simpa only [show (2:ℝ)^4=16 by norm_num] using c3Upg_diagonal_tensor_norm_le hS hI hUg hG.contDiffOn hcoord hGtop hz
  have hpair := c3Upg_gauge_composed_tensor_pairs hc hα.1.le hC hG hslope hcS hT
    hcoord (fun q hq => (hρ q hq).1) hN hm hf hTop
  have hlow : ∀ j, 1 ≤ j → j < 3 → ∀ z ∈ T, ‖iteratedFDerivWithin ℝ j f T z‖ ≤ B :=
    fun j hj hj3 z hz => (hFlow j hj hj3 z hz).trans hKB
  have hplain (x : ℝ × ℝ) (hx : x ∈ S) (y : ℝ × ℝ) (hy : y ∈ S) :
      ‖x-y‖ ≤ E*zDist x y^(α-1/2) := by
    have hz : 0 ≤ zDist x y := zDist_nonneg _ _
    exact (c3Upg_norm_sub_le_zDist x y).trans ((c3Upg_distance_le_holder
      (zDist_nonneg _ _) hD (hdiam x hx y hy) (by linarith only [hα.2])).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hE1) (by positivity)))
  have hweighted (x : ℝ × ℝ) (hx : x ∈ S) (y : ℝ × ℝ) (hy : y ∈ S) :
      ‖x-y‖*x.1^(1/2:ℝ) ≤ E*zDist x y^α := by
    have hz : 0 ≤ zDist x y := zDist_nonneg _ _
    have hr0 := (hρ x hx).1
    calc _ ≤ (E0+E1)*zDist x y^α := by
          have hdist := (c3Upg_norm_sub_le_zDist x y).trans
            (c3Upg_distance_le_holder (zDist_nonneg _ _) hD (hdiam x hx y hy) hα.2.le)
          have hr := Real.rpow_le_rpow (hρ x hx).1 (hρ x hx).2 (by norm_num : (0:ℝ) ≤ 1/2)
          calc _ ≤ (D^(1-α)*zDist x y^α)*D^(1/2:ℝ) :=
                mul_le_mul hdist hr (by positivity) (by positivity)
            _ = E1*zDist x y^α := by dsimp [E1]; ring
            _ ≤ (E0+E1)*zDist x y^α := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hE0) (by positivity)
      _ = _ := rfl
  have hboundH : ∀ x ∈ S, ∀ y ∈ S,
      ‖iteratedFDerivWithin ℝ 3 (f ∘ diagonalGaugeRhoT G) S x-
        iteratedFDerivWithin ℝ 3 (f ∘ diagonalGaugeRhoT G) S y‖ ≤ V*zDist x y^(α-1/2) := by
    intro x hx y hy
    have hz : 0 ≤ zDist x y := zDist_nonneg _ _
    have hr0 := (hρ x hx).1
    have hh := c3Upg_composition_pairs_of_top (by norm_num : 3 ≤ 3) hS hT hcS hcT hf hψ hm
      hB hE hUf (by positivity : 0 ≤ 16*Ug) hH (by norm_num : (0:ℝ) ≤ 1)
      (by positivity : 0 ≤ zDist x y^(α-1/2)) hx hy
      (by simpa only [mul_one] using hplain x hx y hy) hlow hmaplow hFtop hmaptop
      (by simpa only [show (2:ℝ)^3=8 by norm_num,mul_one,mul_assoc,H] using hpair.1 x hx y hy)
    simpa only [mul_one,Nat.cast_ofNat,show (3:ℝ)+1=4 by norm_num,V,A,b,B,E,E0,E1,H] using hh
  have hboundW : ∀ x ∈ S, ∀ y ∈ S, 0 < zDist x y → zDist x y ≤ x.1/2 →
      ‖iteratedFDerivWithin ℝ 3 (f ∘ diagonalGaugeRhoT G) S x-
        iteratedFDerivWithin ℝ 3 (f ∘ diagonalGaugeRhoT G) S y‖*x.1^(1/2:ℝ) ≤ V*zDist x y^α := by
    intro x hx y hy hpos hsmall
    have hz : 0 ≤ zDist x y := zDist_nonneg _ _
    have hr0 := (hρ x hx).1
    have hh := c3Upg_composition_pairs_of_top (by norm_num : 3 ≤ 3) hS hT hcS hcT hf hψ hm
      hB hE hUf (by positivity : 0 ≤ 16*Ug) hH (by positivity : 0 ≤ x.1^(1/2:ℝ))
      (by positivity : 0 ≤ zDist x y^α) hx hy (hweighted x hx y hy) hlow hmaplow hFtop hmaptop
      (by simpa only [show (2:ℝ)^3=8 by norm_num,mul_assoc,H] using hpair.2 x hx y hy hpos hsmall)
    simpa only [Nat.cast_ofNat,show (3:ℝ)+1=4 by norm_num,V,A,b,B,E,E0,E1,H] using hh
  exact (c3Upg_weightedSize_of_tensor_pairs hS (hf.comp (hψ.of_le (by norm_num)) hm)
    hV hV hboundH hboundW).trans_eq (by congr 1; dsimp [V,A,b,B,E,E0,E1,H]; ring)

end CriticalCollapse.Upg277
