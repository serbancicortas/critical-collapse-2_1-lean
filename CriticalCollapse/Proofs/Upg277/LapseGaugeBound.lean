module

public import CriticalCollapse.Proofs.Upg277.GeometryGaugeBound
public import CriticalCollapse.Proofs.Upg277.GaugeLiftHolder

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4b ZClass
open scoped ENNReal

/-- Graph node C3-UPG(iv), quantitative lapse composition
(619–622): the third lapse composition is tame
in its top source sizes and the chart fourth supremum. -/
theorem c3Upg_lapseGauge_composition_le
    {S T : Set (ℝ × ℝ)} {I I' : Set ℝ} {G Gi : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    {β c D K Uf Ug Hf : ℝ}
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    (hcS : Convex ℝ S) (hcT : Convex ℝ T) (hI : UniqueDiffOn ℝ I)
    (hβ : 0 ≤ β ∧ β ≤ 1) (hc : 0 < c) (hD : 0 ≤ D) (hK : 1 ≤ K)
    (hUf : 0 ≤ Uf) (hUg : 0 ≤ Ug) (hHf : 0 ≤ Hf)
    (hG : IsIncrDiffeoOn 4 G Gi I I')
    (hslope : ∀ z ∈ I, c ≤ derivWithin G I z ∧ derivWithin G I z ≤ c⁻¹)
    (hcoord : ∀ q ∈ S, q.2-q.1 ∈ I ∧ q.2+q.1 ∈ I)
    (hρ : ∀ q ∈ S, 0 ≤ q.1)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, zDist x y ≤ D)
    (hm : MapsTo (diagonalGaugeRhoT G) S T) (hf : ContDiffOn ℝ 3 f T)
    (hFlow : ∀ j, 1 ≤ j → j < 3 → ∀ z ∈ T, ‖iteratedFDerivWithin ℝ j f T z‖ ≤ K)
    (hGlow : ∀ j, 1 ≤ j → j ≤ 3 → ∀ z ∈ I, |iteratedDerivWithin j G I z| ≤ K)
    (hFtop : ∀ z ∈ T, ‖iteratedFDerivWithin ℝ 3 f T z‖ ≤ Uf)
    (hGtop : ∀ z ∈ I, |iteratedDerivWithin 4 G I z| ≤ Ug)
    (hFHol : c3xHolderDerivativeSize 3 β T f ≤ ENNReal.ofReal Hf) :
    let E := D^(1-β)
    let B := 8*K
    let b := B+B^2*E+B*E+1
    let A := b+Uf+B+B*(B+Uf)*E+(B+B)*E+8*Hf*(c⁻¹)^β+16*Ug*E
    c3xHolderDerivativeSize 3 β S (f ∘ diagonalGaugeRhoT G) ≤
      ENNReal.ofReal ((Fintype.card (OrderedFinpartition 3):ℝ)*4*b^3*A) := by
  dsimp only
  have hB : 1 ≤ 8*K := by linarith
  have hK0 := zero_le_one.trans hK
  have hψ : ContDiffOn ℝ 4 (diagonalGaugeRhoT G) S := by
    have hp : ContDiffOn ℝ 4 (fun q : ℝ × ℝ => G (q.2+q.1)) S :=
      hG.contDiffOn.comp (by fun_prop) (fun q hq => (hcoord q hq).2)
    have hn : ContDiffOn ℝ 4 (fun q : ℝ × ℝ => G (q.2-q.1)) S :=
      hG.contDiffOn.comp (by fun_prop) (fun q hq => (hcoord q hq).1)
    exact ((hp.sub hn).div_const 2).prodMk ((hp.add hn).div_const 2)
  have hmaplow : ∀ j, 1 ≤ j → j ≤ 3 → ∀ z ∈ S,
      ‖iteratedFDerivWithin ℝ j (diagonalGaugeRhoT G) S z‖ ≤ 8*K := by
    intro j hj hj3 z hz
    have hpow : (2:ℝ)^j ≤ 8 := by
      calc (2:ℝ)^j ≤ 2^3 := pow_le_pow_right₀ (by norm_num) hj3
           _ = 8 := by norm_num
    exact (c3Upg_diagonal_tensor_norm_le hS hI hK0
      (hG.contDiffOn.of_le (by exact_mod_cast (show j ≤ 4 by omega)))
      hcoord (hGlow j hj hj3) hz).trans (mul_le_mul_of_nonneg_right hpow hK0)
  have hmapnext : ∀ z ∈ S, ‖iteratedFDerivWithin ℝ 4 (diagonalGaugeRhoT G) S z‖ ≤ 16*Ug := by
    intro z hz
    simpa only [show (2:ℝ)^4=16 by norm_num] using
      c3Upg_diagonal_tensor_norm_le hS hI hUg hG.contDiffOn hcoord hGtop hz
  have hmapHol : ∀ x ∈ S, ∀ y ∈ S,
      ‖iteratedFDerivWithin ℝ 3 (diagonalGaugeRhoT G) S x-
        iteratedFDerivWithin ℝ 3 (diagonalGaugeRhoT G) S y‖ ≤
          (16*Ug*D^(1-β))*zDist x y^β := by
    intro x hx y hy
    have hz := zDist_nonneg x y
    calc _ ≤ (16*Ug)*‖x-y‖ := c3Upg_tensor_increment_le hS hcS hψ hmapnext hx hy
      _ ≤ (16*Ug)*(D^(1-β)*zDist x y^β) := mul_le_mul_of_nonneg_left
        ((c3Upg_norm_sub_le_zDist x y).trans (c3Upg_distance_le_holder hz hD (hdiam x hx y hy) hβ.2)) (by positivity)
      _ = _ := by ring
  have hh := c3Upg_composition_holder_tame (by norm_num : 3 ≤ 3) hS hT hcS hcT hf
    (hψ.of_le (by norm_num)) hm hB hD (inv_nonneg.mpr hc.le) hβ hUf
    (by positivity : 0 ≤ 8*K) (by positivity : 0 ≤ 8*Hf) (by positivity : 0 ≤ 16*Ug*D^(1-β)) hdiam
    (fun x hx y hy => (c3xGC_diagonalGeometry hc hG hslope (hcoord x hx) (hcoord y hy) (hρ x hx)).1)
    (fun j hj hj3 z hz => (hFlow j hj hj3 z hz).trans (by linarith))
    (fun j hj hj3 => hmaplow j hj hj3.le) hFtop (hmaplow 3 (by norm_num) le_rfl)
    (fun x hx y hy => by simpa only [show (2:ℝ)^3=8 by norm_num] using
      c3Upg_tensor_pairs_of_holderSize hT hf hHf hFHol hx hy) hmapHol
  simpa only [Nat.cast_ofNat,show (3:ℝ)+1=4 by norm_num] using hh

/-- Graph node C3-UPG(iv), both additive lapse gauge terms
(619–622): the two lifted logarithmic slopes
contribute explicitly to the full third Holder bound. -/
theorem c3Upg_lapseGauge_additive_le {S : Set (ℝ × ℝ)} {I : Set ℝ}
    {f : ℝ × ℝ → ℝ} {J : ℝ → ℝ} {β C H : ℝ}
    (hS : UniqueDiffOn ℝ S) (hI : UniqueDiffOn ℝ I) (hβ : 0 ≤ β)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hf : ContDiffOn ℝ 3 f S)
    (hJ : ContDiffOn ℝ 3 J I)
    (hcoord : ∀ q ∈ S, q.2-q.1 ∈ I ∧ q.2+q.1 ∈ I)
    (hTop : c3xHolderDerivativeSize 3 β S f ≤ ENNReal.ofReal C)
    (hHol : holderSemi1 β I (iteratedDerivWithin 3 J I) ≤ ENNReal.ofReal H) :
    c3xHolderDerivativeSize 3 β S
      (fun q => f q+(J (q.2-q.1)+J (q.2+q.1))) ≤ ENNReal.ofReal (8*C+16*(H*2^β)) := by
  let fm := fun q : ℝ × ℝ => J (q.2-q.1)
  let fp := fun q : ℝ × ℝ => J (q.2+q.1)
  have hm : ContDiffOn ℝ 3 fm S := hJ.comp (by fun_prop) (fun q hq => (hcoord q hq).1)
  have hp : ContDiffOn ℝ 3 fp S := hJ.comp (by fun_prop) (fun q hq => (hcoord q hq).2)
  apply c3Upg_holderSize_of_tensor_pairs hS (hf.add (hm.add hp))
  intro x hx y hy
  have hF := c3Upg_tensor_pairs_of_holderSize hS hf hC hTop hx hy
  have hM := c3Upg_lift_tensor_holder_le hS hI (by norm_num : |(-1:ℝ)| ≤ 1) hH hβ
    (fun q hq => by simpa only [neg_one_mul,← sub_eq_add_neg] using (hcoord q hq).1) hJ hHol hx hy
  have hP := c3Upg_lift_tensor_holder_le hS hI (by norm_num : |(1:ℝ)| ≤ 1) hH hβ
    (fun q hq => by simpa only [one_mul] using (hcoord q hq).2) hJ hHol hx hy
  have he (z : ℝ × ℝ) (hz : z ∈ S) :
      iteratedFDerivWithin ℝ 3 (fun q => f q+(fm q+fp q)) S z =
        iteratedFDerivWithin ℝ 3 f S z+
          (iteratedFDerivWithin ℝ 3 fm S z+iteratedFDerivWithin ℝ 3 fp S z) := by
    rw [fun_iteratedFDerivWithin_add_apply (hf z hz) ((hm.add hp) z hz) hS hz,
      fun_iteratedFDerivWithin_add_apply (hm z hz) (hp z hz) hS hz]
  rw [he x hx,he y hy]
  have heq : ∀ a b c d e g : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => ℝ × ℝ) ℝ,
      a+(b+c)-(d+(e+g))=(a-d)+((b-e)+(c-g)) := by intros; abel
  rw [heq]
  calc _ ≤ ‖iteratedFDerivWithin ℝ 3 f S x-iteratedFDerivWithin ℝ 3 f S y‖+
      (‖iteratedFDerivWithin ℝ 3 fm S x-iteratedFDerivWithin ℝ 3 fm S y‖+
        ‖iteratedFDerivWithin ℝ 3 fp S x-iteratedFDerivWithin ℝ 3 fp S y‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ (8*C)*zDist x y^β+((8*(H*2^β))*zDist x y^β+(8*(H*2^β))*zDist x y^β) := by
      gcongr
      · simpa only [show (2:ℝ)^3=8 by norm_num] using hF
      · simpa only [show (2:ℝ)^3=8 by norm_num,neg_one_mul,← sub_eq_add_neg,fm] using hM
      · simpa only [show (2:ℝ)^3=8 by norm_num,one_mul,fp] using hP
    _ = _ := by ring

end CriticalCollapse.Upg277
