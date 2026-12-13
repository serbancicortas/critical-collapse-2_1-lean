module

public import CriticalCollapse.Proofs.NonColl.SeamCorrectedScaleBox
public import CriticalCollapse.Proofs.NonColl.SeamPrescribedFirstStrip
public import CriticalCollapse.Proofs.RrChainB.ChartInverse
public import CriticalCollapse.Proofs.EpsChainB.NegativePowerChart
public import CriticalCollapse.Proofs.RrChainD.FirstStripCorrectedPartials

@[expose] public section

namespace CriticalCollapse.NonColl

open Set NCData Elem EpsChainB RrChainA RrChainB RrChainC Rrx294

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4).
At fixed epsilon the prescribed closed first strip is compact and
avoids the centre. The radius has a strictly positive minimum on it. -/
theorem seamC3S1_compactPhysicalStrip
    {c Λ uIn eps : ℝ} {r : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hc : cEps c eps ≠ 0) (he : 0 < eps) :
    let t := uEps eps
    let S := firstStrip c Λ uIn eps
    (∀ u ∈ Icc uIn t, u < vCurveEps c Λ eps u) →
    ContinuousOn r S → (∀ p ∈ S, p.1 < p.2 → 0 < r p) →
    IsCompact S ∧ ∃ r₀ > 0, ∀ p ∈ S, r₀ ≤ r p := by
  intro t S hWidth hr hPos
  let curve := vCurveEps c Λ eps
  let vend := epsilonSeam c Λ eps
  have ht : t < 0 := uEps_neg he
  have hEnd : vend < 0 := vCurveEps_neg c Λ eps t hΛ hc ht
  have hCurve : Continuous curve := by
    rw [show curve = fun u => -(curveCoeffEps c Λ eps * |u|^((cEps c eps)^2+2)) from
      funext (rrP_curveFormula hc)]
    exact (continuous_const.mul
      (continuous_abs.rpow_const (fun _ => Or.inr (by positivity)))).neg
  have hEq : S = (Icc uIn t ×ˢ Icc (curve uIn) vend) ∩
      {p : ℝ × ℝ | curve p.1 ≤ p.2} := by
    ext p
    constructor
    · intro hp
      have hU : p.1 ∈ Icc uIn t := ⟨hp.1.1,hp.1.2.1⟩
      have hMono := rr64bW_curveStrictMono hΛ hc
      have hLower := hMono.monotoneOn
        (show uIn ∈ Iic (0:ℝ) from hU.1.trans (hU.2.trans ht.le))
        (show p.1 ∈ Iic (0:ℝ) from hU.2.trans ht.le) hU.1
      exact ⟨⟨hU,hLower.trans hp.1.2.2.1,hp.2⟩,hp.1.2.2.1⟩
    · rintro ⟨⟨hU,_,hV⟩,hCurveV⟩
      exact ⟨⟨hU.1,hU.2,hCurveV,hV.trans hEnd.le⟩,hV⟩
  have hComp : IsCompact S := hEq ▸
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le (hCurve.comp continuous_fst) continuous_snd)
  refine ⟨hComp, ?_⟩
  by_cases hN : S.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hComp.exists_isMinOn hN hr
    exact ⟨r p,hPos p hp ((hWidth p.1 ⟨hp.1.1,hp.1.2.1⟩).trans_le hp.1.2.2.1),hmin⟩
  · exact ⟨1,zero_lt_one,fun p hp => False.elim (hN ⟨p,hp⟩)⟩

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, C23 scales).
On the actual corrected chart of the prescribed strip, the incoming,
outgoing and moving-curve scales stay in positive compact intervals.
The radius bound transports by the inverse of the very same chart. -/
theorem seamC3S1_compactCorrectedStripScales
    {c Λ uIn eps z : ℝ} {H : ℝ → ℝ} {r : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hc : cEps c eps ≠ 0) (ha : (cEps c eps)^2 < 1) (he : 0 < eps) :
    let t := uEps eps
    let S := firstStrip c Λ uIn eps
    let b := 1-(cEps c eps)^2
    let Vend := firstStripPowerV c eps (epsilonSeam c Λ eps)
    let J := Icc z Vend
    let P := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
    let χ := renormalizedV H Vend
    let F := fun q : ℝ × ℝ => (q.1,χ q.2)
    let T := F '' (P '' S)
    let inv := Function.invFunOn χ J
    let back := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ (inv q.2))
    let K := (curveCoeffEps c Λ eps)^b
    let β := 2-alphaC (cEps c eps)
    let curveU := fun W : ℝ => -(|inv W|/K)^(1/β)
    (∀ u ∈ Icc uIn t, u < vCurveEps c Λ eps u) →
    ContinuousOn r S → (∀ p ∈ S, p.1 < p.2 → 0 < r p) →
    ContDiffOn ℝ 1 H J → (∀ W ∈ J, |H W| ≤ Real.log 2) →
    MapsTo Prod.snd (P '' S) J →
    IsCompact T ∧
    ∃ r₀ > 0, ∃ uLo > 0, ∃ wLo > 0, ∃ cLo > 0, ∃ uHi wHi cHi : ℝ,
      ∀ q ∈ T, |q.1| ∈ Icc uLo uHi ∧ |q.2| ∈ Icc wLo wHi ∧
        |curveU q.2| ∈ Icc cLo cHi ∧ r₀ ≤ r (back q) := by
  intro t S b Vend J P χ F T inv back K β curveU hWidth hr hPos hH hSmall hJ
  obtain ⟨hS,r₀,hr₀,hLower⟩ := seamC3S1_compactPhysicalStrip hΛ hc he hWidth hr hPos
  have ht : t < 0 := uEps_neg he
  have hEnd : epsilonSeam c Λ eps < 0 := vCurveEps_neg c Λ eps t hΛ hc ht
  have hVend : Vend < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hEnd.ne) _)
  have hb : 0 < b := sub_pos.mpr ha
  have hK : 0 < K := Real.rpow_pos_of_pos (rrP_curveCoefficient_pos hΛ) _
  have hβ : 0 < β := by
    have hEq : β = b*((cEps c eps)^2+2) := by dsimp [β,b,alphaC]; ring
    rw [hEq]
    exact mul_pos hb (by positivity)
  have hP : ContinuousOn P S := by
    refine continuous_fst.continuousOn.prodMk ?_
    exact (negativePowerChart_contDiffOn b 1).continuousOn.comp
      continuous_snd.continuousOn (fun p hp => hp.2.trans_lt hEnd)
  have hχ : ContinuousOn χ J := fun W hW =>
    (rrF1ChDef_hasDerivWithinAt hH.continuousOn hW).continuousWithinAt
  have hF : ContinuousOn F (P '' S) :=
    continuous_fst.continuousOn.prodMk (hχ.comp continuous_snd.continuousOn hJ)
  refine ⟨(hS.image_of_continuousOn hP).image_of_continuousOn hF,?_⟩
  obtain ⟨huLo,hwLo,hcLo,hBox⟩ := seamC3S1_correctedScaleBox (uIn := uIn) ht hVend hK hβ
    hH.continuousOn hSmall
  refine ⟨r₀,hr₀,-t,huLo,|Vend|/2,hwLo,(|Vend|/K)^(1/β),hcLo,
    -uIn,2*|z|,(|z|/K)^(1/β),?_⟩
  rintro q ⟨q',⟨p,hp,rfl⟩,rfl⟩
  have hPJ : (P p).2 ∈ J := hJ (mem_image_of_mem P hp)
  have hInv : inv (χ (P p).2) = (P p).2 := by
    by_cases hz : z < Vend
    · exact (rrF1ChDef_diffeomorphism hz 1 hH).leftInvOn hPJ
    · have hInjective : InjOn χ J :=
        fun x hx y hy _ => le_antisymm
          (hx.2.trans ((not_lt.mp hz).trans hy.1))
          (hy.2.trans ((not_lt.mp hz).trans hx.1))
      exact hInjective.leftInvOn_invFunOn hPJ
  have hBack : back (F (P p)) = p := by
    refine Prod.ext ?_ ?_
    · rfl
    change negativePowerChart b⁻¹ (inv (χ (negativePowerChart b p.2))) = p.2
    rw [show negativePowerChart b p.2 = (P p).2 from rfl,hInv]
    exact negativePowerChart_inverse hb.ne' (hp.2.trans_lt hEnd)
  obtain ⟨hU,hW,hC⟩ := hBox p.1 ⟨hp.1.1,hp.1.2.1⟩ (P p).2 hPJ
  refine ⟨hU,hW,?_,?_⟩
  · simpa only [curveU,F,hInv] using hC
  · rw [hBack]
    exact hLower p hp

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4).
The seven lower-order quantities used in the C23 integral kernels have
one bound on every restriction of the closed corrected strip. Only
the first derivative of the continuous anomaly is used, so the
bound includes both open-side restrictions of the same fields. -/
theorem seamC3S1_compactCorrectedFirstJets
    {P : Set (ℝ × ℝ)} {z b Λ : ℝ} {H : ℝ → ℝ} {O R F : ℝ × ℝ → ℝ}
    (hzb : z < b) (hH : ContDiffOn ℝ 1 H (Icc z b))
    (hP : IsCompact P) (hJ : MapsTo Prod.snd P (Icc z b))
    (hSol : IsDoubleNullSolution 3 Λ P O R F) :
    let J := Icc z b
    let χ := renormalizedV H b
    let changeChart := fun p : ℝ × ℝ => (p.1,χ p.2)
    let T := changeChart '' P
    let inv := Function.invFunOn χ J
    let back := fun q : ℝ × ℝ => (q.1,inv q.2)
    let r := R ∘ back
    let φ := F ∘ back
    let Ω := fun q => O (back q)*Real.exp (-H (inv q.2))
    let L := fun q => Real.log (Ω q)
    ∃ M ≥ 0, ∀ D ⊆ T, UniqueDiffOn ℝ D → ∀ q ∈ D,
      |r q| ≤ M ∧ |Ω q| ≤ M ∧ |partialU D r q| ≤ M ∧ |partialV D r q| ≤ M ∧
      |partialU D φ q| ≤ M ∧ |partialV D φ q| ≤ M ∧ |partialV D L q| ≤ M := by
  intro J χ changeChart T inv back r φ Ω L
  have hDiff := rrF1ChDef_diffeomorphism hzb 1 hH
  have hImage : MapsTo Prod.snd T (Icc (χ z) b) := by
    rintro q ⟨p,hp,rfl⟩
    exact hDiff.mapsTo (hJ hp)
  obtain ⟨hT,hBack,_,_⟩ := RrChainD.rr64b1_correctedPartials hzb hH hSol.2.1 hJ
  have hBackDiff : ContDiffOn ℝ 1 back T := contDiffOn_fst.prodMk
    ((hDiff.contDiffOn_inv.of_le (by norm_num)).comp contDiffOn_snd hImage)
  have hBackJ : MapsTo (fun q : ℝ × ℝ => inv q.2) T J :=
    fun q hq => hDiff.mapsTo_inv (hImage hq)
  have hK : IsCompact T := hP.image_of_continuousOn
    (continuous_fst.continuousOn.prodMk (hDiff.contDiffOn.continuousOn.comp
      continuous_snd.continuousOn hJ))
  have hR : ContDiffOn ℝ 1 r T :=
    (hSol.2.2.2.1.of_le (by norm_num)).comp hBackDiff (fun q hq => (hBack q hq).1)
  have hφ : ContDiffOn ℝ 1 φ T :=
    (hSol.2.2.2.2.1.of_le (by norm_num)).comp hBackDiff (fun q hq => (hBack q hq).1)
  have hΩ : ContDiffOn ℝ 1 Ω T :=
    ((hSol.2.2.1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).comp
      hBackDiff (fun q hq => (hBack q hq).1)).mul
      (hH.comp ((hDiff.contDiffOn_inv.of_le (by norm_num)).comp
        contDiffOn_snd hImage) hBackJ).neg.exp
  have hL : ContDiffOn ℝ 1 L T := hΩ.log (fun q hq =>
    mul_ne_zero (hSol.2.2.2.2.2.1 _ (hBack q hq).1).ne' (Real.exp_ne_zero _))
  let Fsum := fun q => |r q| + |Ω q| + |partialU T r q| + |partialV T r q| +
    |partialU T φ q| + |partialV T φ q| + |partialV T L q|
  have hFsum : ContinuousOn Fsum T :=
    (hR.continuousOn.abs.add hΩ.continuousOn.abs)
      |>.add (DoubleNull.contDiffOn_partialU (n := 0) hR hT).continuousOn.abs
      |>.add (DoubleNull.contDiffOn_partialV (n := 0) hR hT).continuousOn.abs
      |>.add (DoubleNull.contDiffOn_partialU (n := 0) hφ hT).continuousOn.abs
      |>.add (DoubleNull.contDiffOn_partialV (n := 0) hφ hT).continuousOn.abs
      |>.add (DoubleNull.contDiffOn_partialV (n := 0) hL hT).continuousOn.abs
  obtain ⟨M,hM⟩ := (hK.image_of_continuousOn hFsum).bddAbove
  refine ⟨max M 0,le_max_right _ _,fun D hD hDU q hq => ?_⟩
  have hval : Fsum q ≤ max M 0 := (hM (mem_image_of_mem _ (hD hq))).trans (le_max_left _ _)
  have jet {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f T) :
      partialU D f q = partialU T f q ∧ partialV D f q = partialV T f q :=
    ⟨by simpa using mainNoncollapsing_mixedJetRestrict hD hDU hT 1 0 hf hq,
      by simpa using mainNoncollapsing_mixedJetRestrict hD hDU hT 0 1 hf hq⟩
  obtain ⟨hRu,hRv⟩ := jet hR
  obtain ⟨hφu,hφv⟩ := jet hφ
  rw [hRu,hRv,hφu,hφv,(jet hL).2]
  dsimp only [Fsum] at hval
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
    linarith only [hval,abs_nonneg (r q),abs_nonneg (Ω q),abs_nonneg (partialU T r q),
      abs_nonneg (partialV T r q),abs_nonneg (partialU T φ q),
      abs_nonneg (partialV T φ q),abs_nonneg (partialV T L q)]

end CriticalCollapse.NonColl
