module

public import CriticalCollapse.Proofs.NonColl.SeamWholeFirstStrip
public import CriticalCollapse.Proofs.RiEps.DomainRegularity
public import CriticalCollapse.Proofs.Riasm275.MetricCentreLimits

@[expose] public section

namespace CriticalCollapse.NonColl

open Set NCData Elem Rrx294 RrChainA RrChainC
open scoped Topology

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, matching-curve geometry).
On the prescribed Region I and first-strip union, positivity away from
the centre suffices for the trace argument. The Region I crossing patch
and the closed common positive-radius domain are obtained by restriction
of the same solution. -/
theorem seamC3S1_classicalOnPrescribedFirstStrip
    {c Λ uIn : ℝ} (hΛ : Λ < 0) (hc : c ≠ 0) (hIn : uIn < 0)
    (hCut : |uIn| < (curveCoeffEps c Λ 0)^(-(1 / (c^2+1)))) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
    let v := uEps ε
    let G := regionIEps uIn v c Λ ε
    let B := firstStrip c Λ uIn ε
    ∀ {Ω r φ : ℝ × ℝ → ℝ},
    IsDoubleNullSolution 2 Λ (G ∪ B) Ω r φ →
    IsDoubleNullSolution 3 Λ G Ω r φ →
    (∀ p ∈ G ∪ B, p.1 < p.2 → 0 < r p) →
    IsDoubleNullSolution 3 Λ (B ∩ Prod.snd ⁻¹' Iio v) Ω r φ →
    IsDoubleNullSolution 3 Λ (B ∩ Prod.snd ⁻¹' Ioi v) Ω r φ →
    ∃ δ > 0,
      let Q := B ∩ Prod.snd ⁻¹' Icc (v-δ) (v+δ)
      let L := fun p => Real.log (Ω p)
      B ∩ Prod.snd ⁻¹' {v} ⊆ Q ∧ IsDoubleNullSolution 3 Λ Q Ω r φ ∧
      ∀ A ⊆ Q, UniqueDiffOn ℝ A → ∀ p ∈ B ∩ Prod.snd ⁻¹' {v},
        (∀ i j : ℕ, i+j ≤ 3 →
          Filter.Tendsto ((partialU A)^[i] ((partialV A)^[j] φ)) (𝓝[A] p)
            (𝓝 (((partialU Q)^[i] ((partialV Q)^[j] φ)) p)) ∧
          Filter.Tendsto ((partialU A)^[i] ((partialV A)^[j] L)) (𝓝[A] p)
            (𝓝 (((partialU Q)^[i] ((partialV Q)^[j] L)) p))) ∧
        (∀ i j : ℕ, i+j ≤ 4 →
          Filter.Tendsto ((partialU A)^[i] ((partialV A)^[j] r)) (𝓝[A] p)
            (𝓝 (((partialU Q)^[i] ((partialV Q)^[j] r)) p))) := by
  obtain ⟨εCross, hεCross, hCross⟩ := seamC3S1_firstStripCrossingCutoff hΛ hc hIn hCut
  obtain ⟨εWidth, hεWidth, hWidth⟩ := exists_smallEps_orderCutoff hΛ hc hCut
  refine ⟨min εCross εWidth, lt_min hεCross hεWidth, ?_⟩
  intro ε hε v G B Ω r φ hCommon hRegion hr hLeft hRight
  obtain ⟨hce, hav, hlow, hhigh⟩ := hCross ε
    ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  obtain ⟨_, hsmall⟩ := hWidth ε hε.1 (hε.2.trans_le (min_le_right _ _))
  have hv : v < 0 := uEps_neg hε.1
  let C := vCurveEps c Λ ε
  let E := inverseEpsilonCurve c Λ ε
  let star := E v
  have hwidth := vCurveEps_gt_u_onInterval hΛ hce hIn hv hsmall
  have hstar : star ∈ Ioo uIn v :=
    (seamC3S1_firstStripCurveCrossing hΛ hce hε.1 hlow hhigh hav.le).1
  have hCv : C star = v := (rr64bW_inverseCurve hΛ hce hv).2
  have hC : Continuous C := by
    unfold C
    rw [show vCurveEps c Λ ε = fun u =>
        -(curveCoeffEps c Λ ε * |u|^((cEps c ε)^2+2)) from
      funext (rrP_curveFormula hce)]
    exact (continuous_const.mul
      (continuous_abs.rpow_const (fun _ => Or.inr (by positivity)))).neg
  have hE : Continuous E := by
    unfold E inverseEpsilonCurve
    exact ((Real.continuous_rpow_const (by positivity)).comp
      (continuous_id.neg.div_const _)).neg
  let gap := (v-star)/2
  have hgap : 0 < gap := div_pos (sub_pos.mpr hstar.2) two_pos
  let K := Ioo uIn v ∩ {u : ℝ | gap < C u - u}
  have hK : IsOpen K := isOpen_Ioo.inter (isOpen_lt continuous_const (hC.sub continuous_id))
  have hstarK : star ∈ K := by
    refine ⟨hstar, ?_⟩
    change gap < C star - star
    rw [hCv]
    dsimp [gap]
    linarith only [hstar.2]
  let H : Set (ℝ × ℝ) := {p | gap ≤ p.2-p.1}
  let R := G ∩ H
  have hcurveR : MapsTo (fun u => (u,C u)) K R := by
    intro u hu
    have hsep : gap < C u - u := hu.2
    refine ⟨⟨hu.1.1.le, hu.1.2.le, (hwidth u ⟨hu.1.1.le,hu.1.2.le⟩).le, le_rfl⟩, ?_⟩
    exact hsep.le
  have hGclosed : IsClosed G := by
    have heq : G = Prod.fst ⁻¹' Icc uIn v ∩
        ({p : ℝ × ℝ | p.1 ≤ p.2} ∩ {p : ℝ × ℝ | p.2 ≤ C p.1}) := by
      ext p
      exact and_assoc.symm
    rw [heq]
    exact (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd (hC.comp continuous_fst)))
  have hRclosed : IsClosed R :=
    hGclosed.inter (isClosed_le continuous_const (continuous_snd.sub continuous_fst))
  have hRconvex : Convex ℝ R := by
    have hGeq : G = Ri211.regionK ((cEps c ε)^2) (curveCoeffEps c Λ ε) uIn ∩
        {p : ℝ × ℝ | p.1 ≤ v} := by
      ext p
      change (uIn ≤ p.1 ∧ p.1 ≤ v ∧ p.1 ≤ p.2 ∧ p.2 ≤ vCurveEps c Λ ε p.1) ↔
        (uIn ≤ p.1 ∧ p.1 < 0 ∧ p.1 ≤ p.2 ∧
          p.2 ≤ -(curveCoeffEps c Λ ε * |p.1|^((cEps c ε)^2+2))) ∧ p.1 ≤ v
      rw [rrP_curveFormula hce]
      exact ⟨fun hp => ⟨⟨hp.1,hp.2.1.trans_lt hv,hp.2.2.1,hp.2.2.2⟩,hp.2.1⟩,
        fun hp => ⟨hp.1.1,hp.2,hp.1.2.2.1,hp.1.2.2.2⟩⟩
    unfold R
    rw [hGeq]
    exact ((Riasm275.MetricBridge.convex_region (sq_nonneg _) (rrP_curveCoefficient_pos hΛ).le).inter
      (convex_halfSpace_le (LinearMap.fst ℝ ℝ ℝ).isLinear v)).inter
      (convex_halfSpace_ge (LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ).isLinear gap)
  let Hopen : Set (ℝ × ℝ) := {p | gap < p.2-p.1}
  have hHopen : IsOpen Hopen := isOpen_lt continuous_const (continuous_snd.sub continuous_fst)
  have hmemH : (star,v) ∈ Hopen := by
    change gap < v-star
    dsimp [gap]
    linarith only [hstar.2]
  have hGclosure := RiEps.epsilonRegion_subset_closure_interior hav hwidth
  have hpoint : (star,v) ∈ G := by
    rw [← hCv]
    exact (hcurveR hstarK).1
  have hRint : (interior R).Nonempty := by
    obtain ⟨p, hp, hpH⟩ := mem_closure_iff.mp (hGclosure hpoint) Hopen hHopen hmemH
    have hsub : interior G ∩ Hopen ⊆ R := by
      intro q hq
      have hsep : gap < q.2-q.1 := hq.2
      exact ⟨interior_subset hq.1,hsep.le⟩
    exact ⟨p, interior_maximal hsub (isOpen_interior.inter hHopen) ⟨hpH,hp⟩⟩
  have hRc : R ⊆ closure (interior R) := by
    rw [hRconvex.closure_interior_eq_closure_of_nonempty_interior hRint]
    exact subset_closure
  have hRU := uniqueDiffOn_convex hRconvex hRint
  obtain ⟨d,hd,hBall⟩ := Metric.mem_nhds_iff.mp ((hK.preimage hE).mem_nhds hstarK)
  let δ := min d (min (v - C uIn) (epsilonSeam c Λ ε - v)) / 4
  have hδ : 0 < δ := div_pos (lt_min hd (lt_min (sub_pos.mpr hlow) (sub_pos.mpr hhigh))) (by norm_num)
  have hδd : 2*δ < d := by
    dsimp only [δ]
    linarith [min_le_left d (min (v-C uIn) (epsilonSeam c Λ ε-v))]
  have hδlo : C uIn < v-2*δ := by
    dsimp only [δ]
    linarith [(min_le_right d _).trans (min_le_left (v-C uIn) (epsilonSeam c Λ ε-v))]
  have hδhi : v+2*δ < epsilonSeam c Λ ε := by
    dsimp only [δ]
    linarith [(min_le_right d _).trans (min_le_right (v-C uIn) (epsilonSeam c Λ ε-v))]
  have hRange : MapsTo E (Icc (v-2*δ) (v+2*δ)) K := by
    intro w hw
    apply hBall
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [hw.1],by linarith [hw.2]⟩
  let P := B ∩ Prod.snd ⁻¹' Icc (v-2*δ) (v+2*δ)
  let D := R ∪ P
  let S := B ∩ Prod.snd ⁻¹' Ioo (v-2*δ) v
  let T := B ∩ Prod.snd ⁻¹' Ioo v (v+2*δ)
  have hPclosed : IsClosed P := by
    have hBeq : B = (Prod.fst ⁻¹' Icc uIn v ∩
        ({p : ℝ × ℝ | C p.1 ≤ p.2} ∩ {p : ℝ × ℝ | p.2 ≤ 0})) ∩
        {p : ℝ × ℝ | p.2 ≤ epsilonSeam c Λ ε} := by
      ext p
      exact and_congr_left' and_assoc.symm
    have hBclosed : IsClosed B := by
      rw [hBeq]
      exact ((isClosed_Icc.preimage continuous_fst).inter
        ((isClosed_le (hC.comp continuous_fst) continuous_snd).inter
          (isClosed_le continuous_snd continuous_const))).inter
        (isClosed_le continuous_snd continuous_const)
    exact hBclosed.inter (isClosed_Icc.preimage continuous_snd)
  have hPcalc := seamC3S1_firstStripBandCalculus hΛ hce hε.1 hav.le hδlo hδhi
    (W := Icc (v-2*δ) (v+2*δ)) Subset.rfl
    (uniqueDiffOn_Icc (by linarith))
    (by rw [interior_Icc, closure_Ioo (by linarith : v-2*δ ≠ v+2*δ)])
  have hDU : UniqueDiffOn ℝ D := by
    intro p hp
    rcases hp with hpR | hpP
    · exact (hRU p hpR).mono (subset_union_left : R ⊆ D)
    · exact (hPcalc.1 p hpP).mono (subset_union_right : P ⊆ D)
  have hSub : D ⊆ G ∪ B := union_subset_union inter_subset_left inter_subset_left
  have hrD : ∀ p ∈ D, 0 < r p := by
    intro p hp
    apply hr p (hSub hp)
    rcases hp with hpR | hpP
    · have hsep : gap ≤ p.2-p.1 := hpR.2
      exact sub_pos.mp (hgap.trans_le hsep)
    · have hpB : p ∈ firstStrip c Λ uIn ε := hpP.1
      exact (hwidth p.1 ⟨hpB.1.1, hpB.1.2.1⟩).trans_le hpB.1.2.2.1
  have hCalculus (J : Set ℝ) (hJ : IsOpen J) (hJsub : J ⊆ Icc (v-2*δ) (v+2*δ)) :=
    seamC3S1_firstStripBandCalculus hΛ hce hε.1 hav.le hδlo hδhi hJsub hJ.uniqueDiffOn
      (by rw [hJ.interior_eq]; exact subset_closure)
  have hS : IsDoubleNullSolution 3 Λ S Ω r φ :=
    Model2.isDoubleNullSolution_mono hLeft (fun _ hp => ⟨hp.1,hp.2.2⟩)
      (hCalculus _ isOpen_Ioo fun _ hw => ⟨hw.1.le,by linarith [hw.2]⟩).1
  have hT : IsDoubleNullSolution 3 Λ T Ω r φ :=
    Model2.isDoubleNullSolution_mono hRight (fun _ hp => ⟨hp.1,hp.2.1⟩)
      (hCalculus _ isOpen_Ioo fun _ hw => ⟨by linarith [hw.1],hw.2.le⟩).1
  have hBand := seamC3S1_classicalOnPhysicalFirstStripBand hΛ hce hε.1 hav.le hδlo
    (by linarith : v-2*δ < v-δ) (by linarith : v-δ < v)
    (by linarith : v < v+δ) (by linarith : v+δ < v+2*δ) hδhi
    hK inter_subset_left hRange hcurveR (subset_union_left : R ⊆ D) hRc
    (hRclosed.union hPclosed) (Model2.isDoubleNullSolution_mono hCommon hSub hDU)
    (Model2.isDoubleNullSolution_mono hRegion inter_subset_left hRU) hrD
    (subset_union_right : P ⊆ D) hS hT
  have hCover : B ∩ Prod.snd ⁻¹' {v} ⊆ B ∩ Prod.snd ⁻¹' Icc (v-δ) (v+δ) := by
    intro p hp
    have heq : p.2 = v := hp.2
    exact ⟨hp.1,(show p.2 ∈ Icc (v-δ) (v+δ) by rw [heq]; exact ⟨by linarith,by linarith⟩)⟩
  exact ⟨δ,hδ,hCover,hBand.1,fun A hA hUnique p hp => hBand.2 A hA hUnique p (hCover hp)⟩

end CriticalCollapse.NonColl
