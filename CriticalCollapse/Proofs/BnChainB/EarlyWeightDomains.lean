module

public import CriticalCollapse.Proofs.BnChainB.AnomalyWeights
public import CriticalCollapse.Proofs.Prio18.Interfaces
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Proofs.RrChainC.WeightGeometry

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Elem NCData RrChainC Rrx294

/-- Graph node BNCD-W (BNCD-CLOSE §3.1, W1 and W2). Both actual early
regions stay in the same compact negative outgoing band. The moving
upper endpoint is the BNC-02(v) interface. On the first strip the
matching-curve time lies between the point's time and `uEps ε`. -/
theorem bncdW_early_coordinate_bands {n : ℕ} {c Λ uIn εa εb : ℝ}
    (hΛ : Λ < 0) (hc : c ≠ 0) (ha : 0 < εa) (hb : εb < 1) :
    ∃ b > 0, ∀ ε ∈ Icc εa εb,
      (∀ p ∈ regionIEps uIn (uEps ε) c Λ ε,
        |p.1| ∈ Icc ((2 : ℝ)^(-(1/εa))) |uIn| ∧
        |p.2| ∈ Icc b |uIn| ∧
        |coordV n p.2| ∈ Icc (b^(1/(2*(n : ℝ)))) (|uIn|^(1/(2*(n : ℝ))))) ∧
      (∀ p ∈ firstStrip c Λ uIn ε,
        |p.1| ∈ Icc ((2 : ℝ)^(-(1/εa))) |uIn| ∧
        |p.2| ∈ Icc b |vCurveEps c Λ ε uIn| ∧
        |coordV n p.2| ∈ Icc (b^(1/(2*(n : ℝ))))
          (|coordV n (vCurveEps c Λ ε uIn)|) ∧
        inverseEpsilonCurve c Λ ε p.2 ∈ Icc p.1 (uEps ε)) := by
  have hce (ε : ℝ) (hε : ε ∈ Icc εa εb) : cEps c ε ≠ 0 :=
    mul_ne_zero (sub_pos.mpr (hε.2.trans_lt hb)).ne' hc
  have hend (ε : ℝ) (hε : ε ∈ Icc εa εb) : epsilonSeam c Λ ε < 0 :=
    vCurveEps_neg c Λ ε _ hΛ (hce ε hε) (uEps_neg (ha.trans_le hε.1))
  have hcont : ContinuousOn (epsilonSeam c Λ) (Icc εa εb) := by
    have heq : epsilonSeam c Λ = fun ε => vCurve ((1-ε)*c) Λ (uEps ε) := by
      funext ε
      simp only [epsilonSeam, vCurveEps, cEps, zEps, alphaEps, vCurve, zC, alphaC, neg_mul, Real.rpow_eq_pow]
    rw [heq]
    exact (Prio18.bnc02_interfaces hc hΛ.ne ha hb n).1
  obtain ⟨b, hbpos, hband⟩ := bncdW_first_strip_boundary isCompact_Icc hcont
    (fun ε hε => (hend ε hε).ne)
  have hcoord (v : ℝ) : |coordV n v| = |v|^(1/(2*(n : ℝ))) := by
    unfold coordV
    rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  refine ⟨b, hbpos, ?_⟩
  intro ε hε
  have hT := uEps_neg (ha.trans_le hε.1)
  have hmono := rr64bW_curveStrictMono hΛ (hce ε hε)
  have hU (u : ℝ) (hlo : uIn ≤ u) (hhi : u ≤ uEps ε) :
      |u| ∈ Icc ((2 : ℝ)^(-(1/εa))) |uIn| := by
    have hneg := hhi.trans_lt hT
    rw [abs_of_neg hneg, abs_of_neg (hlo.trans_lt hneg)]
    have ht := (bn01_lower_bound (e2 := εb) ha).2 ε hε
    rw [abs_of_neg hT] at ht
    exact ⟨ht.trans (neg_le_neg hhi), neg_le_neg hlo⟩
  have hvlo (v : ℝ) (hv : v ≤ epsilonSeam c Λ ε) : b ≤ |v| :=
    hband ε hε v (by
      rw [abs_of_neg (hend ε hε), abs_of_neg (hv.trans_lt (hend ε hε))]
      exact neg_le_neg hv)
  have hpw {v : ℝ} {M : ℝ} (h : |v| ∈ Icc b M) :
      |coordV n v| ∈ Icc (b^(1/(2*(n : ℝ)))) (M^(1/(2*(n : ℝ)))) := by
    rw [hcoord]
    exact ⟨Real.rpow_le_rpow hbpos.le h.1 (by positivity),
      Real.rpow_le_rpow (abs_nonneg _) h.2 (by positivity)⟩
  constructor
  · intro p hp
    obtain ⟨hu, ht, huv, hv⟩ := hp
    have hs : p.2 ≤ epsilonSeam c Λ ε :=
      hv.trans (hmono.monotoneOn (ht.trans hT.le) hT.le ht)
    have hneg := hs.trans_lt (hend ε hε)
    have hvband : |p.2| ∈ Icc b |uIn| := ⟨hvlo p.2 hs, by
      rw [abs_of_neg hneg, abs_of_neg (hu.trans_lt (huv.trans_lt hneg))]
      exact neg_le_neg (hu.trans huv)⟩
    exact ⟨hU _ hu ht, hvband, hpw hvband⟩
  · intro p hp
    obtain ⟨⟨hu, ht, huv, _⟩, hs⟩ := hp
    have hneg := hs.trans_lt (hend ε hε)
    have hvmin := (hmono.monotoneOn (hu.trans (ht.trans hT.le)) (ht.trans hT.le) hu).trans huv
    have hvband : |p.2| ∈ Icc b |vCurveEps c Λ ε uIn| := ⟨hvlo p.2 hs, by
      rw [abs_of_neg hneg, abs_of_neg (hvmin.trans_lt hneg)]
      exact neg_le_neg hvmin⟩
    obtain ⟨hiq, hcomp⟩ := rr64bW_inverseCurve hΛ (hce ε hε) hneg
    refine ⟨hU _ hu ht, hvband, by rw [hcoord]; exact hpw hvband, ?_, ?_⟩
    · by_contra! h
      have hlt := hmono hiq.le (ht.trans hT.le) h
      rw [hcomp] at hlt
      exact (not_lt_of_ge huv) hlt
    · by_contra! h
      have hlt := hmono hT.le hiq.le h
      rw [hcomp] at hlt
      exact (not_lt_of_ge hs) hlt

/-- Graph node BNCD-W (BNCD-CLOSE §3.1 W2). The first-strip outgoing
coordinates and the time on the matching curve have compact positive
ranges independent of the point and of epsilon in the fixed interval. -/
theorem bncdW_first_strip_coordinate_ranges {n : ℕ} {c Λ uIn εa εb : ℝ}
    (hΛ : Λ < 0) (hc : c ≠ 0) (ha : 0 < εa) (hb : εb < 1) :
    ∃ b > 0, ∃ B > 0, ∀ ε ∈ Icc εa εb, ∀ p ∈ firstStrip c Λ uIn ε,
      |p.1| ∈ Icc ((2 : ℝ)^(-(1/εa))) |uIn| ∧
      |p.2| ∈ Icc b B ∧
      |coordV n p.2| ∈ Icc (b^(1/(2*(n : ℝ)))) (B^(1/(2*(n : ℝ)))) ∧
      |inverseEpsilonCurve c Λ ε p.2| ∈ Icc ((2 : ℝ)^(-(1/εa))) |uIn| := by
  obtain ⟨b,hbpos,hband⟩ := bncdW_early_coordinate_bands (n := n) (uIn := uIn) hΛ hc ha hb
  have hce (ε : ℝ) (hε : ε ∈ Icc εa εb) : cEps c ε ≠ 0 :=
    mul_ne_zero (sub_pos.mpr (hε.2.trans_lt hb)).ne' hc
  have hcoeff : ContinuousOn (fun ε => curveCoeffEps c Λ ε) (Icc εa εb) := by
    have hsq : Continuous (fun ε => (cEps c ε)^2) := by unfold cEps; fun_prop
    have hq : ContinuousOn (fun ε => 1 / (cEps c ε)^2) (Icc εa εb) :=
      continuousOn_const.div hsq.continuousOn (fun ε hε => pow_ne_zero 2 (hce ε hε))
    have hz : ContinuousOn (fun ε => zEps c ε) (Icc εa εb) := by
      unfold zEps
      exact continuousOn_const.sub (continuousOn_const.div
        (continuousOn_const.mul hsq.continuousOn)
        (fun ε hε => mul_ne_zero (by norm_num) (pow_ne_zero 2 (hce ε hε))))
    unfold curveCoeffEps
    exact (continuousOn_const.rpow hz (fun _ _ => Or.inl (by norm_num))).mul
      (continuousOn_const.rpow hq (fun _ _ => Or.inl (abs_ne_zero.mpr hΛ.ne)))
  have hpow : ContinuousOn (fun ε => |uIn|^((cEps c ε)^2+2)) (Icc εa εb) := by
    apply continuousOn_const.rpow
    · unfold cEps
      fun_prop
    · exact fun _ _ => Or.inr (by positivity)
  have hbound : ContinuousOn (fun ε => |vCurveEps c Λ ε uIn|) (Icc εa εb) := by
    refine ((hcoeff.mul hpow).neg.abs).congr (fun ε hε => ?_)
    simp only [RrChainA.rrP_curveFormula (hce ε hε), Pi.mul_apply, Pi.neg_apply]
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hbound
  refine ⟨b,hbpos,max 1 B,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro ε hε p hp
  obtain ⟨hu,hv,hV,hcurve⟩ := (hband ε hε).2 p hp
  have hBε : |vCurveEps c Λ ε uIn| ≤ max 1 B :=
    (hB (mem_image_of_mem _ hε)).trans (le_max_right _ _)
  have hcoord : |coordV n (vCurveEps c Λ ε uIn)| =
      |vCurveEps c Λ ε uIn|^(1/(2*(n : ℝ))) := by
    unfold coordV
    rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have htime := uEps_neg (ha.trans_le hε.1)
  have hinvneg := hcurve.2.trans_lt htime
  refine ⟨hu, ⟨hv.1,hv.2.trans hBε⟩, ⟨hV.1,hV.2.trans ?_⟩, ?_⟩
  · rw [hcoord]
    exact Real.rpow_le_rpow (abs_nonneg _) hBε (by positivity)
  · have huInNeg : uIn < 0 := hp.1.1.trans_lt (hcurve.1.trans_lt hinvneg)
    rw [abs_of_neg hinvneg, abs_of_neg huInNeg]
    have ht := (bn01_lower_bound (e2 := εb) ha).2 ε hε
    rw [abs_of_neg htime] at ht
    exact ⟨ht.trans (neg_le_neg hcurve.2), neg_le_neg (hp.1.1.trans hcurve.1)⟩

/-- Graph node BNCD-W (BNCD-CLOSE §3.1 W3). The three literal anomaly
majorants are bounded on the actual Region I from its intrinsic radius
size. The outgoing lower bound is derived from the source interface. -/
theorem bncdW_regionI_anomaly_bounds {c Λ uIn εa εb alo ahi : ℝ}
    {r : ℝ → ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hc : c ≠ 0) (ha : 0 < εa) (hb : εb < 1)
    (hr : ∀ ε ∈ Icc εa εb, ∀ p ∈ regionIEps uIn (uEps ε) c Λ ε,
      0 ≤ r ε p ∧ r ε p ≤ |p.1|) :
    ∃ C > 0, ∀ ε ∈ Icc εa εb, ∀ p ∈ regionIEps uIn (uEps ε) c Λ ε,
      ∀ a ∈ Icc alo ahi,
      ε*r ε p*(|uEps ε|/|p.2|)^(a+1) ≤ C ∧
      ε*(|uEps ε|^(a+2)*|p.2|^(-a-2)+(r ε p)^2*(|uEps ε|/|p.2|)^(2*a+2)) ≤ C ∧
      ε*|uEps ε|^(a+2)*|p.2|^(-a-3) ≤ C := by
  obtain ⟨b,hbpos,hband⟩ := bncdW_early_coordinate_bands (n := 1) (uIn := uIn) hΛ hc ha hb
  obtain ⟨C,hC,hmajor⟩ := bncdW_anomaly_majorants εa εb |uIn| b |uIn| |uIn| alo ahi ha hbpos
  refine ⟨C,hC,?_⟩
  intro ε hε p hp a haRange
  obtain ⟨hu,hv,_⟩ := (hband ε hε).1 p hp
  have ht : |uEps ε| ≤ |p.1| := by
    have he := uEps_neg (ha.trans_le hε.1)
    have hh : p.1 ≤ uEps ε := hp.2.1
    rw [abs_of_neg he,abs_of_neg (hh.trans_lt he)]
    exact neg_le_neg hh
  exact hmajor ε hε |uEps ε| ⟨le_rfl,ht.trans hu.2⟩ |p.2| hv (r ε p)
    ⟨(hr ε hε p hp).1,(hr ε hε p hp).2.trans hu.2⟩ a haRange

end CriticalCollapse.BnChainB
