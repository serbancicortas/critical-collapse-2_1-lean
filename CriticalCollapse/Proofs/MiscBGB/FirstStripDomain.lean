module

public import CriticalCollapse.Proofs.MiscBGB.CommonBackgroundChart
public import CriticalCollapse.Proofs.MiscBGB.StripCorner
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set B0 NCData

/-- The common-chart first strip of II-F-CLOSE section 1.1:
the image of the physical region between the perturbed matching graph
and its terminal outgoing ray, through the terminal incoming ray. -/
noncomputable def firstStripCommonDomain (n : ℕ) (c Lambda eps uIn : ℝ) :
    Set (ℝ × ℝ) :=
  B0.toUV n '' {p : ℝ × ℝ | p.1 ∈ Icc uIn (Elem.uEps eps) ∧
    vCurveEps c Lambda eps p.1 ≤ p.2 ∧
    p.2 ≤ vCurveEps c Lambda eps (Elem.uEps eps)}

/-- IIF-R/IIF-PHI first-strip coordinate equivalence (II-F-CLOSE section
1.1): the chart image is exactly the region bounded by the image of the
matching graph and the terminal outgoing coordinate. -/
theorem firstStripCommonDomain_iff {n : ℕ} (hn : 1 ≤ n)
    {c Lambda eps uIn : ℝ} (hLambda : Lambda < 0) (he : 0 < eps)
    (hc : cEps c eps ≠ 0) (p : ℝ × ℝ) :
    p ∈ firstStripCommonDomain n c Lambda eps uIn ↔
      p.1 ∈ Icc uIn (Elem.uEps eps) ∧
      B0.b0Vchart n (vCurveEps c Lambda eps p.1) ≤ p.2 ∧
      p.2 ≤ B0.b0Vchart n (vCurveEps c Lambda eps (Elem.uEps eps)) := by
  have hE := Elem.uEps_neg he
  have hG : ∀ u < 0, vCurveEps c Lambda eps u < 0 :=
    fun u hu => vCurveEps_neg c Lambda eps u hLambda hc hu
  constructor
  · rintro ⟨q,hq,rfl⟩
    have hv : q.2 < 0 := hq.2.2.trans_lt (hG _ hE)
    exact ⟨hq.1,
      (B0.b0Vchart_le_iff hn (hG _ (hq.1.2.trans_lt hE)) hv).2 hq.2.1,
      (B0.b0Vchart_le_iff hn hv (hG _ hE)).2 hq.2.2⟩
  · rintro ⟨hu,hlo,hhi⟩
    have hp0 := hhi.trans_lt (B0.b0Vchart_neg (hG _ hE))
    have hv := B0.b0vOfV_neg (n := n) hp0
    have hchart := B0.b0Vchart_b0vOfV hn hp0
    refine ⟨(p.1,B0.b0vOfV n p.2),⟨hu,?_,?_⟩,Prod.ext rfl hchart⟩
    · apply (B0.b0Vchart_le_iff hn (hG _ (hu.2.trans_lt hE)) hv).1
      rwa [hchart]
    · apply (B0.b0Vchart_le_iff hn hv (hG _ hE)).1
      rwa [hchart]

/-- IIF-R/IIF-PHI first-strip regularity geometry (II-F-CLOSE sections
3–4): the actual first strip is convex, has nonempty interior for a
strictly earlier initial ray, and supports unique within-domain
derivatives and interior approximation on all characteristic edges. -/
theorem firstStripCommonDomain_geometry {n : ℕ} (hn : 4 ≤ n)
    {c Lambda eps uIn : ℝ} (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ)))
    (hLambda : Lambda < 0) (he : 0 < eps) (he16 : eps ≤ 1 / 16)
    (huIn : uIn < Elem.uEps eps) :
    let S := firstStripCommonDomain n c Lambda eps uIn
    UniqueDiffOn ℝ S ∧ S ⊆ closure (interior S) := by
  intro S
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : (0 : ℝ) < n := by linarith only [hnR]
  have hc0 : c ≠ 0 := by
    have hfrac : 1 / (2 * (n : ℝ)) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    intro h
    rw [h,zero_pow (by decide : 2 ≠ 0)] at hc
    linarith only [hc,hfrac]
  have hce : cEps c eps ≠ 0 := mul_ne_zero (by linarith only [he16]) hc0
  have hce1 : (cEps c eps) ^ 2 ≤ 1 := by
    have hc1 : c ^ 2 ≤ 1 := by rw [hc]; linarith only [show 0 ≤ 1 / (2 * (n : ℝ)) by positivity]
    have he2 : (1-eps)^2 ≤ 1 := by nlinarith only [he,he16]
    unfold cEps
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right he2 (sq_nonneg c)).trans (by simpa using hc1)
  let e := Elem.uEps eps
  let q := 1 / (2 * (n : ℝ))
  let s := ((cEps c eps)^2 + 2) * q
  let K := (curveCoeffEps c Lambda eps) ^ q
  let f : ℝ → ℝ := fun u => -K * (-u)^s
  have hE : e < 0 := Elem.uEps_neg he
  have hs : 0 < s := by dsimp [s,q]; positivity
  have hs1 : s ≤ 1 := by
    dsimp [s,q]
    rw [mul_one_div]
    exact (div_le_one (by positivity)).2 (by linarith only [hce1,hnR])
  have hKraw : 0 < curveCoeffEps c Lambda eps := by
    unfold curveCoeffEps
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hLambda.ne) _)
  have hK : 0 < K := Real.rpow_pos_of_pos hKraw _
  have hCurve (u : ℝ) (hu : u < 0) : B0.b0Vchart n (vCurveEps c Lambda eps u) = f u := by
    change -|vCurveEps c Lambda eps u| ^ q = _
    rw [epsilon_curve_monomial hce,abs_neg,abs_of_nonneg (by positivity),
      Real.mul_rpow hKraw.le (by positivity),← Real.rpow_mul (abs_nonneg u),abs_of_neg hu]
    simp only [f,K,s,neg_mul]
  have hS : S = {p : ℝ × ℝ | p.1 ∈ Icc uIn e ∧ f p.1 ≤ p.2} ∩ {p | p.2 ≤ f e} := by
    ext p
    constructor
    · intro hp
      obtain ⟨hu,hlo,hhi⟩ := (firstStripCommonDomain_iff (by omega) hLambda he hce p).1 hp
      rw [hCurve _ (hu.2.trans_lt hE)] at hlo
      rw [hCurve _ hE] at hhi
      exact ⟨⟨hu,hlo⟩,hhi⟩
    · rintro ⟨⟨hu,hlo⟩,hhi⟩
      exact (firstStripCommonDomain_iff (by omega) hLambda he hce p).2
        ⟨hu,by rwa [hCurve _ (hu.2.trans_lt hE)],by rwa [hCurve _ hE]⟩
  have hConc : ConcaveOn ℝ (Icc uIn e) (fun u : ℝ => (-u)^s) := by
    refine ⟨convex_Icc _ _,?_⟩
    intro x hx y hy a b ha hb hab
    have hx0 : -x ∈ Ici (0 : ℝ) := neg_nonneg.mpr (hx.2.trans hE.le)
    have hy0 : -y ∈ Ici (0 : ℝ) := neg_nonneg.mpr (hy.2.trans hE.le)
    have hh := (Real.concaveOn_rpow hs.le hs1).2 hx0 hy0 ha hb hab
    simpa only [smul_eq_mul,mul_neg,← neg_add] using hh
  have hConv : ConvexOn ℝ (Icc uIn e) f := by
    simpa only [f,Pi.neg_apply,smul_eq_mul,mul_neg,neg_mul] using hConc.neg.smul hK.le
  have hConvS : Convex ℝ S := by
    rw [hS]
    exact hConv.convex_epigraph.inter (convex_halfSpace_le
      (ContinuousLinearMap.snd ℝ ℝ ℝ).isLinear (f e))
  let W := {p : ℝ × ℝ | uIn < p.1 ∧ p.1 < e ∧ f p.1 < p.2 ∧ p.2 < f e}
  have hWsub : W ⊆ S := by
    rw [hS]
    exact fun p hp => ⟨⟨⟨hp.1.le,hp.2.1.le⟩,hp.2.2.1.le⟩,hp.2.2.2.le⟩
  have hf : Continuous f := by
    dsimp [f]
    fun_prop (disch := exact hs.le)
  have hW : IsOpen W := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt (hf.comp continuous_fst) continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const)))
  let uₘ := (uIn + e) / 2
  have huₘ : uIn < uₘ ∧ uₘ < e := ⟨by dsimp [uₘ]; linarith,by dsimp [uₘ]; linarith⟩
  have hfm : f uₘ < f e := by
    have hp := Real.rpow_lt_rpow (neg_nonneg.mpr hE.le)
      (neg_lt_neg huₘ.2) hs
    exact mul_lt_mul_of_neg_left hp (neg_neg_of_pos hK)
  let pₘ := (uₘ,(f uₘ + f e)/2)
  have hpₘ : pₘ ∈ W := ⟨huₘ.1,huₘ.2,by dsimp [pₘ]; linarith,by dsimp [pₘ]; linarith⟩
  have hInt : (interior S).Nonempty := ⟨pₘ,interior_maximal hWsub hW hpₘ⟩
  exact ⟨uniqueDiffOn_convex hConvS hInt,
    (hConvS.closure_interior_eq_closure_of_nonempty_interior hInt).symm ▸ subset_closure⟩

end CriticalCollapse.MiscBGB
