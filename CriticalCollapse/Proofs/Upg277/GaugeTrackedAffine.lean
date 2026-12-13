module

public import CriticalCollapse.Proofs.Upg277.ScalarGaugeBound
public import CriticalCollapse.Proofs.Upg277.LapseGaugeBound
public import CriticalCollapse.Proofs.Upg277.GaugeAffineArithmetic

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4b ZClass
open scoped ENNReal

/-- Graph node C3-UPG(iv), full quantitative C3X-GC transport
(619–622): one low coefficient controls the sum
of all three transported tracked sizes, including both lapse slope
terms. It precedes the fields, chart and high size. -/
theorem c3Upg_gauge_tracked_affine (α c D K U H J : ℝ) (N : ℕ)
    (hα : 1/2 < α ∧ α < 1) (hc : 0 < c) (hD : 0 ≤ D) (hK : 1 ≤ K)
    (hU : 0 ≤ U) (hH : 0 ≤ H) (hJ : 0 ≤ J) (hN : 2 ≤ c^2*(N:ℝ)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (S T : Set (ℝ × ℝ)) (I I' : Set ℝ)
      (G Gi : ℝ → ℝ) (r w f : ℝ × ℝ → ℝ) (P : ℝ),
      UniqueDiffOn ℝ S → UniqueDiffOn ℝ T → Convex ℝ S → Convex ℝ T → UniqueDiffOn ℝ I →
      IsIncrDiffeoOn 4 G Gi I I' →
      (∀ z ∈ I, c ≤ derivWithin G I z ∧ derivWithin G I z ≤ c⁻¹) →
      (∀ q ∈ S, q.2-q.1 ∈ I ∧ q.2+q.1 ∈ I) →
      (∀ q ∈ S, 0 ≤ q.1 ∧ q.1 ≤ D) →
      (∀ x ∈ S, ∀ y ∈ S, zDist x y ≤ D) → MapsTo (diagonalGaugeRhoT G) S T →
      ContDiffOn ℝ 4 r T → ContDiffOn ℝ 3 w T → ContDiffOn ℝ 3 f T →
      (∀ j, 1 ≤ j → j < 4 → ∀ z ∈ T, ‖iteratedFDerivWithin ℝ j r T z‖ ≤ K) →
      (∀ j, 1 ≤ j → j < 3 → ∀ z ∈ T, ‖iteratedFDerivWithin ℝ j w T z‖ ≤ K) →
      (∀ j, 1 ≤ j → j < 3 → ∀ z ∈ T, ‖iteratedFDerivWithin ℝ j f T z‖ ≤ K) →
      (∀ j, 1 ≤ j → j ≤ 3 → ∀ z ∈ I, |iteratedDerivWithin j G I z| ≤ K) →
      0 ≤ P →
      (∀ z ∈ T, ‖iteratedFDerivWithin ℝ 4 r T z‖ ≤ 16*P) →
      (∀ z ∈ T, ‖iteratedFDerivWithin ℝ 3 w T z‖ ≤ 16*P) →
      (∀ z ∈ T, ‖iteratedFDerivWithin ℝ 3 f T z‖ ≤ 16*P) →
      c3xHolderDerivativeSize 4 (α-1/2) T r ≤ ENNReal.ofReal P →
      c3xHolderDerivativeSize 3 (α-1/2) T w ≤ ENNReal.ofReal P →
      c3xWeightedDerivativeSize 3 α T f ≤ ENNReal.ofReal P →
      (∀ z ∈ I, |iteratedDerivWithin 4 G I z| ≤ U*(1+P)) →
      holderSemi1 (α-1/2) I (iteratedDerivWithin 4 G I) ≤ ENNReal.ofReal (H*(1+P)) →
      ContDiffOn ℝ 3 (fun v => Real.log (derivWithin G I v)) I →
      holderSemi1 (α-1/2) I
        (iteratedDerivWithin 3 (fun v => Real.log (derivWithin G I v)) I) ≤ ENNReal.ofReal (J*(1+P)) →
      c3xWeightedDerivativeSize 3 α S (f ∘ diagonalGaugeRhoT G)+
      c3xHolderDerivativeSize 4 (α-1/2) S (r ∘ diagonalGaugeRhoT G)+
      c3xHolderDerivativeSize 3 (α-1/2) S (fun q => (w ∘ diagonalGaugeRhoT G) q+
        (Real.log (derivWithin G I (q.2-q.1))+Real.log (derivWithin G I (q.2+q.1)))) ≤
        ENNReal.ofReal (A*(1+P)) := by
  let β := α-1/2
  let E := D^(1-β)
  let E' := E+D^(1-α)*D^(1/2:ℝ)
  let B := 8*K
  let b := B+B^2*E+B*E+1
  let b' := B+B^2*E'+B*E'+1
  let L := (c⁻¹)^β+Real.sqrt 2*(c⁻¹)^(1/2:ℝ)*N*(c⁻¹)^α
  let F := 2*(Fintype.card (OrderedFinpartition 3):ℝ)*4*b'^3*
    (b'+16+16*U+B*(B+16)*E'+(B+16*U)*E'+8*L)
  let R := (Fintype.card (OrderedFinpartition 4):ℝ)*5*b^4*
    (b+16+16*U+B*(B+16)*E+(B+16*U)*E+16*(c⁻¹)^β+16*(H*2^β))
  let W := (Fintype.card (OrderedFinpartition 3):ℝ)*4*b^3*
    (b+16+B+B*(B+16)*E+(B+B)*E+8*(c⁻¹)^β+16*U*E)
  let A := F+R+(8*W+16*(J*2^β))
  have hβ : 0 ≤ β ∧ β ≤ 1 := by dsimp [β]; constructor <;> linarith [hα.1,hα.2]
  have hK0 := zero_le_one.trans hK
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hE' : 0 ≤ E' := by dsimp [E']; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hb' : 0 ≤ b' := by dsimp [b']; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  intro S T I I' G Gi r w f P hS hT hcS hcT hI hG hslope hcoord hρ hdiam hm hr hw hf
    hrl hwl hfl hgl hP hrt hwt hft hrH hwH hfH hgt hgH hlog hlH
  have hUP : 0 ≤ U*(1+P) := by positivity
  have hHP : 0 ≤ H*(1+P) := by positivity
  have hJP : 0 ≤ J*(1+P) := by positivity
  have h16P : 0 ≤ 16*P := by positivity
  have hψ : ContDiffOn ℝ 4 (diagonalGaugeRhoT G) S := by
    have hp : ContDiffOn ℝ 4 (fun q : ℝ × ℝ => G (q.2+q.1)) S :=
      hG.contDiffOn.comp (by fun_prop) (fun q hq => (hcoord q hq).2)
    have hn : ContDiffOn ℝ 4 (fun q : ℝ × ℝ => G (q.2-q.1)) S :=
      hG.contDiffOn.comp (by fun_prop) (fun q hq => (hcoord q hq).1)
    exact ((hp.sub hn).div_const 2).prodMk ((hp.add hn).div_const 2)
  have scalar := c3Upg_scalarGauge_weighted_le hS hT hcS hcT hI hα hc hD hK h16P hUP hP
    hG hslope hcoord hρ hdiam hN hm hf hfl hgl hft hgt hfH
  have hsn := c3Upg_gauge_numeric_affine hb' hB hE' hP
    (show 16*P ≤ 16*(1+P) by linarith only [hP]) (show 16*(U*(1+P)) ≤ (16*U)*(1+P) by exact le_of_eq (by ring))
    (show 8*L*P ≤ (8*L)*(1+P) from mul_le_mul_of_nonneg_left (by linarith only [hP]) (by positivity)) (show (0:ℝ) ≤ 0*(1+P) by simp)
  have hs : c3xWeightedDerivativeSize 3 α S (f ∘ diagonalGaugeRhoT G) ≤ ENNReal.ofReal (F*(1+P)) := by
    apply scalar.trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp only [F]
    have hn := mul_le_mul_of_nonneg_left hsn
      (show 0 ≤ 2*(Fintype.card (OrderedFinpartition 3):ℝ)*4*b'^3 by positivity)
    simpa only [mul_zero,add_zero,mul_assoc,β,E,E',B,b',L] using hn
  have radius := c3Upg_radiusGauge_holder_le hS hT hcS hcT hI hβ hc hD hK h16P hUP hP hHP
    hG hslope hcoord (fun q hq => (hρ q hq).1) hdiam hm hr hrl hgl hrt hgt hrH hgH
  have hrn := c3Upg_gauge_numeric_affine hb hB hE hP
    (show 16*P ≤ 16*(1+P) by linarith only [hP]) (show 16*(U*(1+P)) ≤ (16*U)*(1+P) by exact le_of_eq (by ring))
    (show 16*P*(c⁻¹)^β ≤ (16*(c⁻¹)^β)*(1+P) by have hh := mul_le_mul_of_nonneg_left (show P ≤ 1+P by linarith only [hP]) (show 0 ≤ 16*(c⁻¹)^β by positivity); simpa only [mul_assoc,mul_left_comm,mul_comm] using hh)
    (show 16*((H*(1+P))*2^β) ≤ (16*(H*2^β))*(1+P) by exact le_of_eq (by ring))
  have hrs : c3xHolderDerivativeSize 4 β S (r ∘ diagonalGaugeRhoT G) ≤ ENNReal.ofReal (R*(1+P)) := by
    apply radius.trans (ENNReal.ofReal_le_ofReal ?_)
    have hn := mul_le_mul_of_nonneg_left hrn
      (show 0 ≤ (Fintype.card (OrderedFinpartition 4):ℝ)*5*b^4 by positivity)
    simpa only [mul_assoc,β,E,B,b,R] using hn
  have lapse := c3Upg_lapseGauge_composition_le hS hT hcS hcT hI hβ hc hD hK h16P hUP hP
    hG hslope hcoord (fun q hq => (hρ q hq).1) hdiam hm hw hwl hgl hwt hgt hwH
  have hwn := c3Upg_gauge_numeric_affine hb hB hE hP
    (show 16*P ≤ 16*(1+P) by linarith only [hP]) (show B ≤ B*(1+P) by simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1 ≤ 1+P by linarith only [hP]) hB)
    (show 8*P*(c⁻¹)^β ≤ (8*(c⁻¹)^β)*(1+P) by have hh := mul_le_mul_of_nonneg_left (show P ≤ 1+P by linarith only [hP]) (show 0 ≤ 8*(c⁻¹)^β by positivity); simpa only [mul_assoc,mul_left_comm,mul_comm] using hh)
    (show 16*(U*(1+P))*E ≤ (16*U*E)*(1+P) by exact le_of_eq (by ring))
  have hws : c3xHolderDerivativeSize 3 β S (w ∘ diagonalGaugeRhoT G) ≤ ENNReal.ofReal (W*(1+P)) := by
    apply lapse.trans (ENNReal.ofReal_le_ofReal ?_)
    have hn := mul_le_mul_of_nonneg_left hwn
      (show 0 ≤ (Fintype.card (OrderedFinpartition 3):ℝ)*4*b^3 by positivity)
    simpa only [mul_assoc,β,E,B,b,W] using hn
  have hadd := c3Upg_lapseGauge_additive_le hS hI hβ.1 (by positivity : 0 ≤ W*(1+P)) hJP
    (hw.comp (hψ.of_le (by norm_num)) hm) hlog hcoord hws hlH
  calc _ ≤ ENNReal.ofReal (F*(1+P))+ENNReal.ofReal (R*(1+P))+
        ENNReal.ofReal (8*(W*(1+P))+16*((J*(1+P))*2^β)) := add_le_add (add_le_add hs hrs) hadd
       _ = ENNReal.ofReal (A*(1+P)) := by
         rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
         congr 1; dsimp [A]; ring

end CriticalCollapse.Upg277
