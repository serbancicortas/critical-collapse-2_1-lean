module

public import CriticalCollapse.Proofs.NonColl.SeamSweptPasting
public import CriticalCollapse.Proofs.Geom.BPast

@[expose] public section

namespace CriticalCollapse.FrontierS5

open Set Geom NCData Elem Rrx294 RrChainA RrChainC

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4). The Region I and first
strip cover the compact mixed domain, and coverage of the strip by the
mixed development puts the matching curve on or above the centre. -/
theorem mixedDomainOfStrip {a c Λ eps : ℝ}
    (hΛ : Λ < 0) (hc : cEps c eps ≠ 0) (he : 0 < eps) :
    let t := uEps eps
    let X := epsilonSeam c Λ eps
    let G := regionIEps a t c Λ eps
    let B := firstStrip c Λ a eps
    B ⊆ kM a t X →
      G ∪ B = kM a t X ∧ ∀ u ∈ Icc a t, (u,u) ∈ G := by
  intro t X G B hB
  have ht : t < 0 := uEps_neg he
  have hX : X < 0 := vCurveEps_neg c Λ eps t hΛ hc ht
  have hm := (rr64bW_curveStrictMono hΛ hc).monotoneOn
  have hC (u : ℝ) (hu : u ≤ t) : vCurveEps c Λ eps u ≤ X :=
    hm (hu.trans ht.le) ht.le hu
  refine ⟨Subset.antisymm (union_subset ?_ hB) ?_, ?_⟩
  · intro p hp
    exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans (hC _ hp.2.1)⟩
  · intro p hp
    rcases le_total p.2 (vCurveEps c Λ eps p.1) with h | h
    · exact Or.inl ⟨hp.1,hp.2.1,hp.2.2.1,h⟩
    · exact Or.inr ⟨⟨hp.1,hp.2.1,h,hp.2.2.2.trans hX.le⟩,hp.2.2.2⟩
  · intro u hu
    have hCu := hC u hu.2
    have hpu : (u,vCurveEps c Λ eps u) ∈ B :=
      ⟨⟨hu.1,hu.2,le_rfl,hCu.trans hX.le⟩,hCu⟩
    exact ⟨hu.1,hu.2,le_rfl,(hB hpu).2.2.1⟩

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4). A nonempty seam band
has unique within-domain derivatives even when the seam meets the
matching curve at the initial edge of the strip. -/
theorem stripBandUniqueDiff {c Λ a eps d : ℝ}
    (hΛ : Λ < 0) (hc : cEps c eps ≠ 0) (he : 0 < eps) (ha : a ≤ uEps eps)
    (hd : 0 < d) (hlo : vCurveEps c Λ eps a ≤ uEps eps)
    (hhi : uEps eps+d < epsilonSeam c Λ eps) :
    UniqueDiffOn ℝ (firstStrip c Λ a eps ∩ Prod.snd ⁻¹' Icc (uEps eps-d) (uEps eps+d)) := by
  let t := uEps eps
  let C := vCurveEps c Λ eps
  let E := inverseEpsilonCurve c Λ eps
  let X := epsilonSeam c Λ eps
  let W := Icc (t-d) (t+d)
  let L : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (C a) X ∧ p.2 ∈ W ∧ p.1 ≤ p.2}
  let F : ℝ × ℝ → ℝ × ℝ := fun p => (E p.1,p.2)
  let G : ℝ × ℝ → ℝ × ℝ := fun p => (C p.1,p.2)
  have ht : t < 0 := uEps_neg he
  have hX : X < 0 := vCurveEps_neg c Λ eps t hΛ hc ht
  have hm := rr64bW_curveStrictMono hΛ hc
  have hleft (u : ℝ) (hu : u < 0) : E (C u) = u := by
    obtain ⟨hneg,hcomp⟩ := rr64bW_inverseCurve hΛ hc (vCurveEps_neg c Λ eps u hΛ hc hu)
    exact hm.injOn hneg.le hu.le hcomp
  have hcoef : 0 < curveCoeffEps c Λ eps := by
    unfold curveCoeffEps
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hE (x : ℝ) (hx : x < 0) : DifferentiableAt ℝ E x := by
    have hne := (div_pos (neg_pos.mpr hx) hcoef).ne'
    unfold E inverseEpsilonCurve
    exact (((Real.contDiffAt_rpow_const_of_ne (n := 1) hne).comp x
      (contDiffAt_id.neg.div_const _)).neg).differentiableAt one_ne_zero
  have hC (x : ℝ) (hx : x < 0) : DifferentiableAt ℝ C x := by
    change DifferentiableAt ℝ (vCurveEps c Λ eps) x
    rw [show vCurveEps c Λ eps = fun u =>
      -(curveCoeffEps c Λ eps * |u|^((cEps c eps)^2+2)) from funext (rrP_curveFormula hc)]
    have had : DifferentiableAt ℝ (fun u : ℝ => |u|) x :=
      differentiableAt_abs hx.ne
    exact (had.rpow_const (Or.inl (abs_ne_zero.mpr hx.ne))).const_mul _ |>.neg
  have hFL : F '' L = firstStrip c Λ a eps ∩ Prod.snd ⁻¹' W := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      have hq₀ := hq.1.2.trans_lt hX
      obtain ⟨hen,heq⟩ := rr64bW_inverseCurve hΛ hc hq₀
      have hEa : a ≤ E q.1 := by
        by_contra! h
        exact (not_lt_of_ge hq.1.1) (heq ▸ hm hen.le (ha.trans ht.le) h)
      have hEt : E q.1 ≤ t := by
        by_contra! h
        exact (not_lt_of_ge hq.1.2) (heq ▸ hm ht.le hen.le h)
      have hvX : q.2 ≤ X := hq.2.1.2.trans hhi.le
      exact ⟨⟨⟨hEa,hEt,heq.symm ▸ hq.2.2,hvX.trans hX.le⟩,hvX⟩,hq.2.1⟩
    · intro hp
      have hp₀ : p.1 < 0 := hp.1.1.2.1.trans_lt ht
      exact ⟨G p,⟨⟨hm.monotoneOn (ha.trans ht.le) hp₀.le hp.1.1.1,
        hm.monotoneOn hp₀.le ht.le hp.1.1.2.1⟩,hp.2,hp.1.1.2.2.1⟩,
        Prod.ext (hleft _ hp₀) rfl⟩
  have hcL : Convex ℝ L := by
    intro x hx y hy α β hα hβ hsum
    exact ⟨convex_Icc _ _ hx.1 hy.1 hα hβ hsum,
      convex_Icc _ _ hx.2.1 hy.2.1 hα hβ hsum,
      Geom.convComb_le hα hβ hx.2.2 hy.2.2⟩
  have hInt : (interior L).Nonempty := by
    let O : Set (ℝ × ℝ) :=
      {p | C a < p.1} ∩ {p | p.1 < X} ∩ (Prod.snd ⁻¹' Ioo (t-d) (t+d)) ∩
        {p | p.1 < p.2}
    have hO : IsOpen O :=
      (((isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_fst continuous_const)).inter
        (isOpen_Ioo.preimage continuous_snd)).inter (isOpen_lt continuous_fst continuous_snd)
    have hOL : O ⊆ L := by
      intro p hp
      exact ⟨⟨hp.1.1.1.le,hp.1.1.2.le⟩,Ioo_subset_Icc_self hp.1.2,hp.2.le⟩
    have hN : O.Nonempty := by
      have hlo' : C a ≤ t := hlo
      have hhi' : t+d < X := hhi
      exact ⟨(t+d/4,t+d/2),⟨⟨⟨by change C a < t+d/4; linarith,
        by change t+d/4 < X; linarith⟩,
        by change t-d < t+d/2 ∧ t+d/2 < t+d; constructor <;> linarith⟩,
        by change t+d/4 < t+d/2; linarith⟩⟩
    exact hN.mono (interior_maximal hOL hO)
  change UniqueDiffOn ℝ (firstStrip c Λ a eps ∩ Prod.snd ⁻¹' W)
  rw [← hFL]
  apply (uniqueDiffOn_convex hcL hInt).image (f' := fderiv ℝ F)
  · intro p hp
    exact (((hE p.1 (hp.1.2.trans_lt hX)).comp p differentiableAt_fst).prodMk
      differentiableAt_snd).hasFDerivAt.hasFDerivWithinAt
  · intro p hp
    have hp₀ := hp.1.2.trans_lt hX
    obtain ⟨hFp₀,hcomp⟩ := rr64bW_inverseCurve hΛ hc hp₀
    have hGq : G (F p) = p := Prod.ext hcomp rfl
    have hFdiff : DifferentiableAt ℝ F p :=
      ((hE p.1 hp₀).comp p differentiableAt_fst).prodMk differentiableAt_snd
    have hGdiff : DifferentiableAt ℝ G (F p) :=
      ((hC (F p).1 hFp₀).comp (F p) differentiableAt_fst).prodMk differentiableAt_snd
    have hID : F ∘ G =ᶠ[nhds (F p)] id := by
      filter_upwards [continuous_fst.continuousAt.eventually_lt continuousAt_const hFp₀] with q hq
      exact Prod.ext (hleft q.1 hq) rfl
    have hDF : HasFDerivAt F (fderiv ℝ F p) (G (F p)) := by
      rw [hGq]
      exact hFdiff.hasFDerivAt
    have hlin := ((hDF.comp (F p) hGdiff.hasFDerivAt).congr_of_eventuallyEq
      hID.symm).fderiv.symm.trans fderiv_id
    exact Function.Surjective.denseRange (fun q =>
      ⟨fderiv ℝ G (F p) q, DFunLike.congr_fun hlin q⟩)

end CriticalCollapse.FrontierS5
