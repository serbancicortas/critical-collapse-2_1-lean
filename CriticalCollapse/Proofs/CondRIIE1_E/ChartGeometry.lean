module

public import CriticalCollapse.Proofs.EpsChainB.NegativePowerChart
public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripSource
public import CriticalCollapse.Proofs.EpsChainB.SourcePowerJacobian
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects

@[expose] public section

namespace CriticalCollapse.Cond

open Set Elem NCData EpsChainB RrChainA RrChainC Rrx294

set_option autoImplicit false

/-- The strip's labelled power coordinate agrees with its outgoing chart on
the negative half-line. -/
theorem riiE1E_powerLabel {c eps v : ℝ} (ha : (cEps c eps)^2 < 1) (hv : v < 0) :
    firstStripPowerV c eps v = negativePowerChart (1-(cEps c eps)^2) v := by
  unfold firstStripPowerV firstStripIndex negativePowerChart
  rw [firstStripPower_exponent ha, abs_of_neg hv]

theorem riiE1E_powerRegularity {c Λ uIn eps : ℝ} (hΛ : Λ < 0) (he : 0 < eps)
    (hd : cEps c eps ≠ 0) (ha : (cEps c eps)^2 < 1) :
    ContDiffOn ℝ ⊤ (firstStripPowerV c eps) (Iio 0) ∧
      ∀ p ∈ firstStrip c Λ uIn eps, firstStripPowerV c eps p.2 < 0 := by
  constructor
  · have h : ContDiffOn ℝ ⊤ (negativePowerChart (1-(cEps c eps)^2)) (Iio 0) :=
      (contDiffOn_id.neg.rpow_const_of_ne (fun v hv => (neg_pos.mpr hv).ne')).neg
    exact h.congr (fun _ hx => riiE1E_powerLabel ha hx)
  · intro p hp
    have hpv : p.2 < 0 := hp.2.trans_lt (vCurveEps_neg c Λ eps _ hΛ hd (uEps_neg he))
    rw [riiE1E_powerLabel ha hpv]
    exact neg_lt_zero.mpr (Real.rpow_pos_of_pos (neg_pos.mpr hpv) _)

private theorem closure_snd_lt {T : Set (ℝ × ℝ)} {s : ℝ}
    (hT : Convex ℝ T) (hc : IsClosed T) {p : ℝ × ℝ} (hp : p ∈ T) (hps : p.2 < s) :
    closure (T ∩ Prod.snd ⁻¹' Iio s) = T ∩ Prod.snd ⁻¹' Iic s := by
  apply Subset.antisymm
  · exact closure_minimal (inter_subset_inter Subset.rfl (preimage_mono Iio_subset_Iic_self))
      (hc.inter (isClosed_Iic.preimage continuous_snd))
  · intro q hq
    apply closure_mono (s := openSegment ℝ q p) _ (segment_subset_closure_openSegment (left_mem_segment ℝ q p))
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨hT hq.1 hp ha.le hb.le hab, ?_⟩
    change a*q.2 + b*p.2 < s
    calc
      a*q.2 + b*p.2 < a*s + b*s :=
        add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hq.2 ha.le)
          (mul_lt_mul_of_pos_left hps hb)
      _ = s := by rw [← add_mul, hab, one_mul]

private theorem closure_snd_gt {T : Set (ℝ × ℝ)} {s : ℝ}
    (hT : Convex ℝ T) (hc : IsClosed T) {p : ℝ × ℝ} (hp : p ∈ T) (hps : s < p.2) :
    closure (T ∩ Prod.snd ⁻¹' Ioi s) = T ∩ Prod.snd ⁻¹' Ici s := by
  apply Subset.antisymm
  · exact closure_minimal (inter_subset_inter Subset.rfl (preimage_mono Ioi_subset_Ici_self))
      (hc.inter (isClosed_Ici.preimage continuous_snd))
  · intro q hq
    apply closure_mono (s := openSegment ℝ q p) _ (segment_subset_closure_openSegment (left_mem_segment ℝ q p))
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨hT hq.1 hp ha.le hb.le hab, ?_⟩
    change s < a*q.2 + b*p.2
    calc
      s = a*s + b*s := by rw [← add_mul, hab, one_mul]
      _ < a*q.2 + b*p.2 :=
        add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hq.2 ha.le)
          (mul_lt_mul_of_pos_left hps hb)

private theorem image_closure_in_compact {S E : Set (ℝ × ℝ)} {P : ℝ × ℝ → ℝ × ℝ}
    (hS : IsCompact S) (hE : E ⊆ S) (hP : ContinuousOn P S) :
    P '' closure E = closure (P '' E) := by
  have hSub := closure_minimal hE hS.isClosed
  have hCont := hP.mono hSub
  have hImage := (hS.of_isClosed_subset isClosed_closure hSub).image_of_continuousOn hCont
  exact hCont.image_closure.antisymm
    (closure_minimal (image_mono subset_closure) hImage.isClosed)

/-- The right closed side is the closure of the strict right side. The
same holds on the left whenever the incoming fibre extends below the
seam. In the remaining case the strict left side is empty and its
closed-half-space intersection is at most a singleton. -/
theorem riiE1E_sideGeometry {c Λ uIn eps : ℝ} (hΛ : Λ < 0) (he : 0 < eps)
    (hu : uIn < uEps eps) (hTop : uEps eps < epsilonSeam c Λ eps)
    (ha₀ : 3/4 ≤ (cEps c eps)^2) (ha₁ : (cEps c eps)^2 < 1) :
    let t := uEps eps
    let S := firstStrip c Λ uIn eps
    let P := fun q : ℝ × ℝ => (q.1, negativePowerChart (1-(cEps c eps)^2) q.2)
    let T := P '' S
    let left := S ∩ Prod.snd ⁻¹' Iic t
    let leftOpen := S ∩ Prod.snd ⁻¹' Iio t
    let right := S ∩ Prod.snd ⁻¹' Ici t
    let rightOpen := S ∩ Prod.snd ⁻¹' Ioi t
    (T ⊆ closure (interior T)) ∧ closure rightOpen = right ∧
      (vCurveEps c Λ eps uIn < t → closure leftOpen = left) ∧
      (t ≤ vCurveEps c Λ eps uIn → leftOpen = ∅ ∧ left.Subsingleton) := by
  intro t S P T left leftOpen right rightOpen
  let X := epsilonSeam c Λ eps
  let C := vCurveEps c Λ eps
  let b := 1-(cEps c eps)^2
  have ht : t < 0 := uEps_neg he
  have hd := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha₀)
  have hb : 0 < b := sub_pos.mpr ha₁
  have hX : X < 0 := vCurveEps_neg c Λ eps t hΛ hd ht
  have hMono := rr64bW_curveStrictMono hΛ hd
  have hNeg (p : ℝ × ℝ) (hp : p ∈ S) : p.2 < 0 := hp.2.trans_lt hX
  have hCurve : Continuous C := by
    change Continuous (vCurveEps c Λ eps)
    rw [show vCurveEps c Λ eps = fun u =>
      -(curveCoeffEps c Λ eps*|u|^((cEps c eps)^2+2)) from funext (rrP_curveFormula hd)]
    exact (continuous_const.mul (continuous_abs.rpow_const fun _ => Or.inr (by positivity))).neg
  have hSClosed : IsClosed S := by
    have hS : S = ((Prod.fst ⁻¹' Icc uIn t) ∩
        ({p : ℝ × ℝ | C p.1 ≤ p.2} ∩ {p : ℝ × ℝ | p.2 ≤ 0})) ∩ Prod.snd ⁻¹' Iic X := by
      ext p
      exact and_congr_left' and_assoc.symm
    rw [hS]
    exact ((isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le (hCurve.comp continuous_fst) continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))).inter (isClosed_Iic.preimage continuous_snd)
  have hRect : S ⊆ Icc uIn t ×ˢ Icc (C uIn) X := by
    intro p hp
    exact ⟨⟨hp.1.1, hp.1.2.1⟩,
      (hMono.monotoneOn (hu.trans ht).le (hp.1.2.1.trans ht.le) hp.1.1).trans hp.1.2.2.1, hp.2⟩
  have hCompact := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hSClosed hRect
  have hP : ContinuousOn P S := continuousOn_fst.prodMk
    ((negativePowerChart_contDiffOn b 1).continuousOn.comp continuousOn_snd hNeg)
  have hPowMono := (negativePowerChart_diffeomorphism hb 1).strictMonoOn
  have hPinj : InjOn P S := by
    intro p hp q hq hh
    have hfst := congrArg (fun x : ℝ × ℝ => x.1) hh
    have hsnd := congrArg (fun x : ℝ × ℝ => x.2) hh
    exact Prod.ext hfst (hPowMono.injOn (hNeg p hp) (hNeg q hq) hsnd)
  obtain ⟨hK, _⟩ := firstStripPower_coefficient_uniform (c := c) (eps := eps) hΛ ha₀ ha₁
  have hβ : 0 < 2-alphaC (cEps c eps) := by
    change 0 < 2-(cEps c eps)^2*((cEps c eps)^2+1)
    nlinarith only [mul_pos (sub_pos.mpr ha₁) (show 0 < (cEps c eps)^2+2 by positivity)]
  have hβ₁ : 2-alphaC (cEps c eps) ≤ 1 := by
    change 2-(cEps c eps)^2*((cEps c eps)^2+1) ≤ 1
    nlinarith only [ha₀, sq_nonneg ((cEps c eps)^2-(3/4:ℝ))]
  have hEq : T = {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ t ∧
    -((curveCoeffEps c Λ eps)^b*|p.1|^(2-alphaC (cEps c eps))) ≤ p.2 ∧
    p.2 ≤ -((curveCoeffEps c Λ eps)^b*|t|^(2-alphaC (cEps c eps)))} :=
    firstStripPower_eq_realFirstStrip hΛ hd ha₁ ht
  have hGeo := realFirstStrip_calculus hu ht hK hβ hβ₁
  have hConvex : Convex ℝ T := hEq ▸ hGeo.1
  have hDense : T ⊆ closure (interior T) := hEq ▸ hGeo.2.2.2
  have hClosed : IsClosed T := (hCompact.image_of_continuousOn hP).isClosed
  let σ := negativePowerChart b t
  have hImage {A B : Set ℝ} (hAB : ∀ p ∈ S, p.2 ∈ A ↔ (P p).2 ∈ B) :
      P '' (S ∩ Prod.snd ⁻¹' A) = T ∩ Prod.snd ⁻¹' B := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨mem_image_of_mem P hp.1, (hAB p hp.1).mp hp.2⟩
    · rintro ⟨⟨p, hp, rfl⟩, hq⟩
      exact ⟨p, ⟨hp, (hAB p hp).mpr hq⟩, rfl⟩
  have hLI := hImage (A := Iio t) (B := Iio σ)
    (fun p hp => (hPowMono.lt_iff_lt (hNeg p hp) ht).symm)
  have hLC := hImage (A := Iic t) (B := Iic σ)
    (fun p hp => (hPowMono.le_iff_le (hNeg p hp) ht).symm)
  have hRI := hImage (A := Ioi t) (B := Ioi σ)
    (fun p hp => (hPowMono.lt_iff_lt ht (hNeg p hp)).symm)
  have hRC := hImage (A := Ici t) (B := Ici σ)
    (fun p hp => (hPowMono.le_iff_le ht (hNeg p hp)).symm)
  refine ⟨hDense, ?_, ?_, ?_⟩
  · have hp : (t, X) ∈ S := ⟨⟨hu.le, le_rfl, le_rfl, hX.le⟩, le_rfl⟩
    have hh := closure_snd_gt hConvex hClosed (mem_image_of_mem P hp) (hPowMono ht hX hTop)
    apply (hPinj.image_eq_image_iff (closure_minimal inter_subset_left hSClosed) inter_subset_left).mp
    rw [image_closure_in_compact hCompact inter_subset_left hP, hRI, hRC, hh]
  · intro hLow
    have hCin : C uIn < 0 := vCurveEps_neg c Λ eps uIn hΛ hd (hu.trans ht)
    have hp : (uIn, C uIn) ∈ S := ⟨⟨le_rfl, hu.le, le_rfl, hCin.le⟩, (hLow.trans hTop).le⟩
    have hh := closure_snd_lt hConvex hClosed (mem_image_of_mem P hp) (hPowMono hCin ht hLow)
    apply (hPinj.image_eq_image_iff (closure_minimal inter_subset_left hSClosed) inter_subset_left).mp
    rw [image_closure_in_compact hCompact inter_subset_left hP, hLI, hLC, hh]
  · intro hLow
    have hMin (p : ℝ × ℝ) (hp : p ∈ S) : t ≤ C p.1 :=
      hLow.trans (hMono.monotoneOn (hu.trans ht).le (hp.1.2.1.trans ht.le) hp.1.1)
    refine ⟨eq_empty_iff_forall_notMem.mpr (fun p hp => ?_), ?_⟩
    · exact (not_lt_of_ge ((hMin p hp.1).trans hp.1.1.2.2.1)) hp.2
    · intro p hp q hq
      have hpt : p.2 = t := le_antisymm hp.2 ((hMin p hp.1).trans hp.1.1.2.2.1)
      have hqt : q.2 = t := le_antisymm hq.2 ((hMin q hq.1).trans hq.1.1.2.2.1)
      have hpC := le_antisymm (hp.1.1.2.2.1.trans hp.2) (hMin p hp.1)
      have hqC := le_antisymm (hq.1.1.2.2.1.trans hq.2) (hMin q hq.1)
      exact Prod.ext (hMono.injOn (hp.1.1.2.1.trans ht.le) (hq.1.1.2.1.trans ht.le)
        (hpC.trans hqC.symm)) (hpt.trans hqt.symm)

end CriticalCollapse.Cond
