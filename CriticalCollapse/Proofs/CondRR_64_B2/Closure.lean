module

public import CriticalCollapse.Proofs.FrontierSIDES.ChartSlabs
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter NCData Elem EpsChainB RrChainC DoubleNull
open RrChainB RrChainA Rrx294
open scoped Topology

/-- The two sides are dense in the full first strip in the power chart.
The incoming and upper outgoing edges stay in the closure. -/
theorem rr64B2_firstStripSideClosure {c Λ uIn eps : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hIn : uIn < uEps eps)
    (ha₀ : 3/4 ≤ (cEps c eps)^2) (ha₁ : (cEps c eps)^2 < 1) :
    let B := firstStrip c Λ uIn eps
    let t := uEps eps
    let P := fun p : ℝ × ℝ => (p.1, negativePowerChart (1-(cEps c eps)^2) p.2)
    let Bleft := B ∩ Prod.snd ⁻¹' Iio t
    let Bright := B ∩ Prod.snd ⁻¹' Ioi t
    P '' B ⊆ closure ((P '' Bleft) ∪ (P '' Bright)) := by
  intro B t P Bleft Bright
  let A : Set (ℝ × ℝ) := Prod.snd ⁻¹' ({t}ᶜ : Set ℝ)
  have hA : Dense A := (dense_compl_singleton t).preimage isOpenMap_snd
  have hBoth : B ∩ A ⊆ Bleft ∪ Bright := by
    rintro p ⟨hpB, hpA⟩
    have hp : p.2 ≠ t := hpA
    rcases hp.lt_or_gt with hlt | hgt
    · exact Or.inl ⟨hpB, hlt⟩
    · exact Or.inr ⟨hpB, hgt⟩
  have hInt : interior B ⊆ closure (Bleft ∪ Bright) :=
    (hA.open_subset_closure_inter isOpen_interior).trans
      (closure_mono ((inter_subset_inter_left _ interior_subset).trans hBoth))
  have hB : B ⊆ closure (Bleft ∪ Bright) :=
    (FrontierSIDES.rr64b2Sides_physicalInterior hΛ he hIn ha₀ ha₁).trans
      (closure_minimal hInt isClosed_closure)
  have hP : Continuous P := by
    apply continuous_fst.prodMk
    exact (continuous_snd.neg.rpow_const (fun _ => Or.inr (sub_nonneg.2 ha₁.le))).neg
  rw [← image_union]
  rintro _ ⟨p, hp, rfl⟩
  exact mem_closure_image hP.continuousAt (hB hp)

/-- Extend a continuous bound from the open sides with the same coefficient. -/
theorem rr64B2_boundOnClosure {S T : Set (ℝ × ℝ)} {f weight : ℝ × ℝ → ℝ}
    (hST : S ⊆ T) (hT : T ⊆ closure S) (hf : ContinuousOn f T)
    (hw : ContinuousOn weight T) {C : ℝ} (h : ∀ q ∈ S, |f q| ≤ C*weight q) :
    ∀ q ∈ T, |f q| ≤ C*weight q := by
  intro q hq
  have : (𝓝[S] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hT hq)
  exact le_of_tendsto_of_tendsto
    ((hf.abs q hq).mono_left (nhdsWithin_mono q hST))
    (((continuousOn_const.mul hw) q hq).mono_left (nhdsWithin_mono q hST))
    (eventually_nhdsWithin_of_forall h)

/-- Any continuous full-strip reading inherits the two open-side bounds
with their original coefficient. This applies to each of the seven
readings supplied by the SEAM interface. -/
theorem rr64B2_closeFirstStripReading {c Λ uIn eps C : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hIn : uIn < uEps eps)
    (ha₀ : 3/4 ≤ (cEps c eps)^2) (ha₁ : (cEps c eps)^2 < 1)
    {f weight : ℝ × ℝ → ℝ} :
    let B := firstStrip c Λ uIn eps
    let t := uEps eps
    let P := fun p : ℝ × ℝ => (p.1, negativePowerChart (1-(cEps c eps)^2) p.2)
    let T := P '' B
    ContinuousOn f T → ContinuousOn weight T →
    (∀ right : Bool, ∀ q ∈ P '' (B ∩ Prod.snd ⁻¹' (if right then Ioi t else Iio t)),
      |f q| ≤ C*weight q) →
    ∀ q ∈ T, |f q| ≤ C*weight q := by
  intro B t P T hf hw hBounds
  let S := (P '' (B ∩ Prod.snd ⁻¹' Iio t)) ∪ (P '' (B ∩ Prod.snd ⁻¹' Ioi t))
  have hST : S ⊆ T := union_subset (image_mono inter_subset_left) (image_mono inter_subset_left)
  have hTS : T ⊆ closure S := rr64B2_firstStripSideClosure hΛ he hIn ha₀ ha₁
  exact rr64B2_boundOnClosure hST hTS hf hw (fun q hq =>
    hq.elim (hBounds false q) (hBounds true q))

/-- The second lapse jet and both third matter jets retain the open-side
coefficient on the closed side. The weights are read in the power chart. -/
theorem rr64B2_closeSideBounds
    {S T : Set (ℝ × ℝ)} {L r φ weightL weightR weightφ : ℝ × ℝ → ℝ}
    {χ : ℝ → ℝ} {C : ℝ}
    (hST : S ⊆ T) (hT : T ⊆ closure S)
    (hχ : ContinuousOn χ (Prod.snd '' T)) :
    let F := fun p : ℝ × ℝ => (p.1,χ p.2)
    let D := F '' T
    let E := F '' S
    UniqueDiffOn ℝ D → UniqueDiffOn ℝ E →
    ContDiffOn ℝ 3 L D → ContDiffOn ℝ 3 r D → ContDiffOn ℝ 3 φ D →
    ContinuousOn weightL T → ContinuousOn weightR T → ContinuousOn weightφ T →
    (∀ q ∈ S,
      |partialV E (partialV E L) (F q)| ≤ C*weightL q ∧
      |partialV E (partialV E (partialV E r)) (F q)| ≤ C*weightR q ∧
      |Real.sqrt (r (F q))*partialV E (partialV E (partialV E φ)) (F q)| ≤ C*weightφ q) →
    ∀ q ∈ T,
      |partialV D (partialV D L) (F q)| ≤ C*weightL q ∧
      |partialV D (partialV D (partialV D r)) (F q)| ≤ C*weightR q ∧
      |Real.sqrt (r (F q))*partialV D (partialV D (partialV D φ)) (F q)| ≤ C*weightφ q := by
  intro F D E hD hE hL hr hφ hwL hwR hwφ hBounds
  have hED : E ⊆ D := image_mono hST
  have hF : ContinuousOn F T := continuousOn_fst.prodMk
    (hχ.comp continuousOn_snd (mapsTo_image _ _))
  have restrictJets (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ 3 f D) :
      EqOn (partialV E (partialV E f)) (partialV D (partialV D f)) E ∧
      EqOn (partialV E (partialV E (partialV E f))) (partialV D (partialV D (partialV D f))) E ∧
      ContinuousOn (partialV D (partialV D f)) D ∧
      ContinuousOn (partialV D (partialV D (partialV D f))) D := by
    have h₁ := contDiffOn_partialV (n := 2) hf hD
    have h₂ := contDiffOn_partialV (n := 1) h₁ hD
    have h₃ := contDiffOn_partialV (n := 0) h₂ hD
    have e₁ : EqOn (partialV E f) (partialV D f) E := fun p hp =>
      Model2.partialV_subset hED hE hp (hf.differentiableOn (by norm_num) p (hED hp))
    have e₂ : EqOn (partialV E (partialV E f)) (partialV D (partialV D f)) E := by
      intro p hp
      rw [partialV_congr e₁ hp]
      exact Model2.partialV_subset hED hE hp (h₁.differentiableOn (by norm_num) p (hED hp))
    refine ⟨e₂, ?_, h₂.continuousOn, h₃.continuousOn⟩
    intro p hp
    rw [partialV_congr e₂ hp]
    exact Model2.partialV_subset hED hE hp (h₂.differentiableOn (by norm_num) p (hED hp))
  obtain ⟨eL, _, cL, _⟩ := restrictJets L hL
  obtain ⟨_, eR, _, cR⟩ := restrictJets r hr
  obtain ⟨_, eφ, _, cφ⟩ := restrictJets φ hφ
  have hLBound := rr64B2_boundOnClosure hST hT (cL.comp hF (mapsTo_image _ _)) hwL
    (fun q hq => (eL (mem_image_of_mem F hq)) ▸ (hBounds q hq).1)
  have hRBound := rr64B2_boundOnClosure hST hT (cR.comp hF (mapsTo_image _ _)) hwR
    (fun q hq => (eR (mem_image_of_mem F hq)) ▸ (hBounds q hq).2.1)
  have hφBound := rr64B2_boundOnClosure hST hT
    ((hr.continuousOn.sqrt.mul cφ).comp hF (mapsTo_image _ _)) hwφ
    (fun q hq => (eφ (mem_image_of_mem F hq)) ▸ (hBounds q hq).2.2)
  exact fun q hq => ⟨hLBound q hq, hRBound q hq, hφBound q hq⟩

/-- Each monomial used as a full-strip weight is continuous for all real
exponents, including at the matching curve and the incoming edge. -/
theorem rr64B2_firstStripWeightContinuous {c Λ uIn eps z : ℝ} {H : ℝ → ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hd : cEps c eps ≠ 0) :
    let d := cEps c eps
    let b := 1-d^2
    let B := firstStrip c Λ uIn eps
    let P := fun p : ℝ × ℝ => (p.1, negativePowerChart b p.2)
    let T := P '' B
    let Vend := firstStripPowerV c eps (epsilonSeam c Λ eps)
    let J := Icc z Vend
    let χ := renormalizedV H Vend
    let K := (curveCoeffEps c Λ eps)^b
    let β := 2-alphaC d
    z < Vend → ContDiffOn ℝ 1 H J → MapsTo Prod.snd T J →
    ∀ i j k : ℝ, ContinuousOn (fun q : ℝ × ℝ =>
      |q.1|^i * |χ q.2|^j * |-(|q.2|/K)^(1/β)|^k) T := by
  intro d b B P T Vend J χ K β hz hH hMap i j k
  have hEnd : epsilonSeam c Λ eps < 0 :=
    vCurveEps_neg c Λ eps _ hΛ hd (uEps_neg he)
  have hVend : Vend < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hEnd.ne) _)
  have hDiff := rrF1ChDef_diffeomorphism hz 1 hH
  have hTop (q : ℝ × ℝ) (hq : q ∈ T) : χ q.2 ≤ Vend := (hDiff.mapsTo (hMap hq)).2
  have hIncoming (q : ℝ × ℝ) (hq : q ∈ T) : q.1 < 0 := by
    obtain ⟨p, hp, rfl⟩ := hq
    exact hp.1.2.1.trans_lt (uEps_neg he)
  have hK : 0 < K := Real.rpow_pos_of_pos (rrP_curveCoefficient_pos hΛ) _
  have hRaw := (continuousOn_snd.abs.div_const K :
    ContinuousOn (fun q : ℝ × ℝ => |q.2|/K) T)
  have hRawPos (q : ℝ × ℝ) (hq : q ∈ T) : 0 < |q.2|/K :=
    div_pos (abs_pos.mpr ((hMap hq).2.trans_lt hVend).ne) hK
  have hU : ContinuousOn (fun q : ℝ × ℝ => |q.1|^i) T :=
    continuousOn_fst.abs.rpow_const fun q hq => Or.inl (abs_pos.mpr (hIncoming q hq).ne).ne'
  have hV : ContinuousOn (fun q : ℝ × ℝ => |χ q.2|^j) T :=
    (hDiff.contDiffOn.continuousOn.comp continuousOn_snd hMap).abs.rpow_const
      fun q hq => Or.inl (abs_pos.mpr ((hTop q hq).trans_lt hVend).ne).ne'
  have hY : ContinuousOn (fun q : ℝ × ℝ => |-(|q.2|/K)^(1/β)|^k) T :=
    (hRaw.rpow_const (fun q hq => Or.inl (hRawPos q hq).ne')).neg.abs.rpow_const
      fun q hq => Or.inl (abs_pos.mpr (neg_ne_zero.mpr
        (Real.rpow_pos_of_pos (hRawPos q hq) (1/β)).ne')).ne'
  exact (hU.mul hV).mul hY

end CriticalCollapse.Cond
