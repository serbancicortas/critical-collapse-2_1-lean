module

public import CriticalCollapse.Proofs.Upg277.CompositionHolderBound
public import CriticalCollapse.Proofs.Upg277.DiagonalTensorBounds
public import CriticalCollapse.Proofs.Upg277.TensorInputs
public import CriticalCollapse.Proofs.Cext206.GaugeGeometry

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4b ZClass
open scoped ENNReal

/-- Graph node C3-UPG(iv), quantitative C3X-GC geometry transport
(619–622): a diagonal fourth-order chart gives
an explicit tame fourth Holder bound for the radius. The chart's
fourth sup/Holder sizes and source fourth sup/Holder sizes occur
linearly; all lower chart tensors are derived from its low jets. -/
theorem c3Upg_radiusGauge_holder_le
    {S T : Set (ℝ × ℝ)} {I I' : Set ℝ} {G Gi : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    {β c D K Uf Ug Hf Hg : ℝ}
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    (hcS : Convex ℝ S) (hcT : Convex ℝ T) (hI : UniqueDiffOn ℝ I)
    (hβ : 0 ≤ β ∧ β ≤ 1) (hc : 0 < c) (hD : 0 ≤ D) (hK : 1 ≤ K)
    (hUf : 0 ≤ Uf) (hUg : 0 ≤ Ug) (hHf : 0 ≤ Hf) (hHg : 0 ≤ Hg)
    (hG : IsIncrDiffeoOn 4 G Gi I I')
    (hslope : ∀ z ∈ I, c ≤ derivWithin G I z ∧ derivWithin G I z ≤ c⁻¹)
    (hcoord : ∀ q ∈ S, q.2-q.1 ∈ I ∧ q.2+q.1 ∈ I)
    (hρ : ∀ q ∈ S, 0 ≤ q.1)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, zDist x y ≤ D)
    (hm : MapsTo (diagonalGaugeRhoT G) S T) (hf : ContDiffOn ℝ 4 f T)
    (hFlow : ∀ j, 1 ≤ j → j < 4 → ∀ z ∈ T, ‖iteratedFDerivWithin ℝ j f T z‖ ≤ K)
    (hGlow : ∀ j, 1 ≤ j → j ≤ 3 → ∀ z ∈ I, |iteratedDerivWithin j G I z| ≤ K)
    (hFtop : ∀ z ∈ T, ‖iteratedFDerivWithin ℝ 4 f T z‖ ≤ Uf)
    (hGtop : ∀ z ∈ I, |iteratedDerivWithin 4 G I z| ≤ Ug)
    (hFHol : c3xHolderDerivativeSize 4 β T f ≤ ENNReal.ofReal Hf)
    (hGHol : holderSemi1 β I (iteratedDerivWithin 4 G I) ≤ ENNReal.ofReal Hg) :
    let E := D^(1-β)
    let B := 8*K
    let b := B+B^2*E+B*E+1
    let A := b+Uf+16*Ug+B*(B+Uf)*E+(B+16*Ug)*E+16*Hf*(c⁻¹)^β+16*(Hg*2^β)
    c3xHolderDerivativeSize 4 β S (f ∘ diagonalGaugeRhoT G) ≤
      ENNReal.ofReal ((Fintype.card (OrderedFinpartition 4):ℝ)*5*b^4*A) := by
  dsimp only
  have hB : 1 ≤ 8*K := by linarith
  have hK0 := zero_le_one.trans hK
  have hψ : ContDiffOn ℝ 4 (diagonalGaugeRhoT G) S := by
    have hp : ContDiffOn ℝ 4 (fun q : ℝ × ℝ => G (q.2+q.1)) S :=
      hG.contDiffOn.comp (by fun_prop) (fun q hq => (hcoord q hq).2)
    have hn : ContDiffOn ℝ 4 (fun q : ℝ × ℝ => G (q.2-q.1)) S :=
      hG.contDiffOn.comp (by fun_prop) (fun q hq => (hcoord q hq).1)
    exact ((hp.sub hn).div_const 2).prodMk ((hp.add hn).div_const 2)
  have hmaplow : ∀ j, 1 ≤ j → j < 4 → ∀ z ∈ S,
      ‖iteratedFDerivWithin ℝ j (diagonalGaugeRhoT G) S z‖ ≤ 8*K := by
    intro j hj hj4 z hz
    exact (c3Upg_diagonal_tensor_norm_le hS hI hK0
      (hG.contDiffOn.of_le (by exact_mod_cast (show j ≤ 4 by omega)))
      hcoord (hGlow j hj (by omega)) hz).trans
        (mul_le_mul_of_nonneg_right (show (2:ℝ)^j ≤ 8 by
          calc (2:ℝ)^j ≤ 2^3 := pow_le_pow_right₀ (by norm_num) (by omega)
               _ = 8 := by norm_num) hK0)
  have hh := c3Upg_composition_holder_tame (by norm_num : 3 ≤ 4) hS hT hcS hcT hf hψ hm
    hB hD (inv_nonneg.mpr hc.le) hβ hUf (by positivity : 0 ≤ 16*Ug)
    (by positivity : 0 ≤ 16*Hf) (by positivity : 0 ≤ 16*(Hg*2^β)) hdiam
    (fun x hx y hy => (c3xGC_diagonalGeometry hc hG hslope (hcoord x hx) (hcoord y hy) (hρ x hx)).1)
    (fun j hj hj4 z hz => (hFlow j hj hj4 z hz).trans (by linarith)) hmaplow hFtop
    (fun z hz => by simpa only [show (2:ℝ)^4=16 by norm_num] using
      c3Upg_diagonal_tensor_norm_le hS hI hUg hG.contDiffOn hcoord hGtop hz)
    (fun x hx y hy => by simpa only [show (2:ℝ)^4=16 by norm_num] using
      c3Upg_tensor_pairs_of_holderSize hT hf hHf hFHol hx hy)
    (fun x hx y hy => by simpa only [show (2:ℝ)^4=16 by norm_num] using
      c3Upg_diagonal_tensor_holder_le hS hI hHg hβ.1 hG.contDiffOn hcoord hGHol hx hy)
  simpa only [Nat.cast_ofNat,show (4:ℝ)+1=5 by norm_num] using hh

end CriticalCollapse.Upg277
