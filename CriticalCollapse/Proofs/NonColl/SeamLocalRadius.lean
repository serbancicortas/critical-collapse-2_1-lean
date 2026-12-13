module

public import CriticalCollapse.Proofs.NonColl.SeamWholeFirstStrip
public import CriticalCollapse.Proofs.NonColl.FullWidth
public import CriticalCollapse.Proofs.RiEps.DomainRegularity
public import CriticalCollapse.Proofs.Riasm275.MetricCentreLimits

@[expose] public section

namespace CriticalCollapse.NonColl

open Set NCData Elem Rrx294 RrChainA RrChainC
open scoped Topology

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, matching-curve geometry).
The prescribed seam has a compact crossing neighbourhood with a positive
radius lower bound. The trace argument restricts the common solution
to that neighbourhood, including a Region I patch around the matching
curve, and uses its two classical open sides. -/
theorem seamC3S1_classicalOnLocalRadiusBand
    {c Λ uIn : ℝ} (hΛ : Λ < 0) (hc : c ≠ 0) (hIn : uIn < 0)
    (hCut : |uIn| < (curveCoeffEps c Λ 0)^(-(1 / (c^2+1)))) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
    let v := uEps ε
    let G := regionIEps uIn v c Λ ε
    let B := firstStrip c Λ uIn ε
    ∀ {Ω r φ : ℝ × ℝ → ℝ},
    IsDoubleNullSolution 2 Λ (G ∪ B) Ω r φ →
    IsDoubleNullSolution 3 Λ G Ω r φ →
    (∃ s m r₀ : ℝ, 0 < s ∧ inverseEpsilonCurve c Λ ε v < m ∧ m < v ∧ 0 < r₀ ∧
      ∀ p ∈ (G ∪ B) ∩ (Icc uIn m ×ˢ Icc (v-s) (v+s)), r₀ ≤ r p) →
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
  intro ε hε v G B Ω r φ hCommon hRegion hRadius hLeft hRight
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
  obtain ⟨s,m,r₀,hs,hsm,hm,hr₀,hRadius⟩ := hRadius
  let gap := (v-star)/2
  have hgap : 0 < gap := div_pos (sub_pos.mpr hstar.2) two_pos
  let K := (Ioo uIn m ∩ {u : ℝ | gap < C u - u}) ∩ C ⁻¹' Ioo (v-s) (v+s)
  have hK : IsOpen K := (isOpen_Ioo.inter (isOpen_lt continuous_const (hC.sub continuous_id))).inter
    (isOpen_Ioo.preimage hC)
  have hKr : K ⊆ Ioo uIn v := fun _ hu => ⟨hu.1.1.1,hu.1.1.2.trans hm⟩
  have hstarK : star ∈ K := by
    refine ⟨⟨⟨hstar.1,hsm⟩,?_⟩,?_⟩
    · change gap < C star - star
      rw [hCv]
      dsimp [gap]
      linarith only [hstar.2]
    · change C star ∈ Ioo (v-s) (v+s)
      rw [hCv]
      exact ⟨by linarith,by linarith⟩
  let H : Set (ℝ × ℝ) := {p | gap ≤ p.2-p.1} ∩
    (Prod.fst ⁻¹' Iic m ∩ Prod.snd ⁻¹' Icc (v-s) (v+s))
  let R := G ∩ H
  have hcurveR : MapsTo (fun u => (u,C u)) K R := by
    intro u hu
    have hsep : gap < C u - u := hu.1.2
    have hCu : C u ∈ Ioo (v-s) (v+s) := hu.2
    have hU := hKr hu
    exact ⟨⟨hU.1.le,hU.2.le,(hwidth u ⟨hU.1.le,hU.2.le⟩).le,le_rfl⟩,
      hsep.le,hu.1.1.2.le,Ioo_subset_Icc_self hCu⟩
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
    hGclosed.inter ((isClosed_le continuous_const (continuous_snd.sub continuous_fst)).inter
      ((isClosed_Iic.preimage continuous_fst).inter (isClosed_Icc.preimage continuous_snd)))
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
      ((convex_halfSpace_ge (LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ).isLinear gap).inter
        (((convex_Iic m).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).inter
          ((convex_Icc (v-s) (v+s)).linear_preimage (LinearMap.snd ℝ ℝ ℝ))))
  let Hopen : Set (ℝ × ℝ) := {p | gap < p.2-p.1} ∩
    (Prod.fst ⁻¹' Iio m ∩ Prod.snd ⁻¹' Ioo (v-s) (v+s))
  have hHopen : IsOpen Hopen := (isOpen_lt continuous_const (continuous_snd.sub continuous_fst)).inter
    ((isOpen_Iio.preimage continuous_fst).inter (isOpen_Ioo.preimage continuous_snd))
  have hmemH : (star,v) ∈ Hopen := by
    refine ⟨?_,hsm,⟨by linarith,by linarith⟩⟩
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
      have hsep : gap < q.2-q.1 := hq.2.1
      have hu : q.1 < m := hq.2.2.1
      exact ⟨interior_subset hq.1,hsep.le,hu.le,Ioo_subset_Icc_self hq.2.2.2⟩
    exact ⟨p, interior_maximal hsub (isOpen_interior.inter hHopen) ⟨hpH,hp⟩⟩
  have hRc : R ⊆ closure (interior R) := by
    rw [hRconvex.closure_interior_eq_closure_of_nonempty_interior hRint]
    exact subset_closure
  have hRU := uniqueDiffOn_convex hRconvex hRint
  obtain ⟨d,hd,hBall⟩ := Metric.mem_nhds_iff.mp ((hK.preimage hE).mem_nhds hstarK)
  let w := min (v - C uIn) (epsilonSeam c Λ ε - v)
  let δ := min (min d s) w / 4
  have hw : 0 < w := lt_min (sub_pos.mpr hlow) (sub_pos.mpr hhigh)
  have hδ : 0 < δ := div_pos (lt_min (lt_min hd hs) hw) (by norm_num)
  have hδd : 2*δ < d := by
    dsimp only [δ]
    linarith [(min_le_left (min d s) w).trans (min_le_left d s)]
  have hδs : 2*δ < s := by
    dsimp only [δ]
    linarith [(min_le_left (min d s) w).trans (min_le_right d s)]
  have hδlo : C uIn < v-2*δ := by
    dsimp only [δ]
    linarith [(min_le_right (min d s) w).trans (min_le_left (v-C uIn) (epsilonSeam c Λ ε-v))]
  have hδhi : v+2*δ < epsilonSeam c Λ ε := by
    dsimp only [δ]
    linarith [(min_le_right (min d s) w).trans (min_le_right (v-C uIn) (epsilonSeam c Λ ε-v))]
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
    apply hr₀.trans_le (hRadius p ⟨hSub hp,?_⟩)
    rcases hp with hpR | hpP
    · exact ⟨⟨hpR.1.1,hpR.2.2.1⟩,hpR.2.2.2⟩
    · have hpB : p ∈ firstStrip c Λ uIn ε := hpP.1
      have hPv : p.2 < 0 := by
        exact hpB.2.trans_lt (vCurveEps_neg c Λ ε v hΛ hce hv)
      obtain ⟨hEn,hEq⟩ := rr64bW_inverseCurve hΛ hce hPv
      have hpE : p.1 ≤ E p.2 := by
        by_contra! hlt
        have hlt' := rr64bW_curveStrictMono hΛ hce hEn.le (hpB.1.2.1.trans hv.le) hlt
        rw [hEq] at hlt'
        exact hlt'.not_ge hpB.1.2.2.1
      have hEm : E p.2 < m := (hRange hpP.2).1.1.2
      exact ⟨⟨hpB.1.1,hpE.trans hEm.le⟩,⟨by linarith [hpP.2.1],by linarith [hpP.2.2]⟩⟩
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
    hK hKr hRange hcurveR (subset_union_left : R ⊆ D) hRc
    (hRclosed.union hPclosed) (Model2.isDoubleNullSolution_mono hCommon hSub hDU)
    (Model2.isDoubleNullSolution_mono hRegion inter_subset_left hRU) hrD
    (subset_union_right : P ⊆ D) hS hT
  have hCover : B ∩ Prod.snd ⁻¹' {v} ⊆ B ∩ Prod.snd ⁻¹' Icc (v-δ) (v+δ) := by
    intro p hp
    have heq : p.2 = v := hp.2
    exact ⟨hp.1,(show p.2 ∈ Icc (v-δ) (v+δ) by rw [heq]; exact ⟨by linarith,by linarith⟩)⟩
  exact ⟨δ,hδ,hCover,hBand.1,fun A hA hUnique p hp => hBand.2 A hA hUnique p (hCover hp)⟩

private theorem firstStrip_contDiffOn_of_band
    {B : Set (ℝ × ℝ)} {v δ : ℝ} {k : WithTop ℕ∞} {f : ℝ × ℝ → ℝ}
    (hδ : 0 < δ)
    (hL : ContDiffOn ℝ k f (B ∩ Prod.snd ⁻¹' Iio v))
    (hR : ContDiffOn ℝ k f (B ∩ Prod.snd ⁻¹' Ioi v))
    (hBand : ContDiffOn ℝ k f (B ∩ Prod.snd ⁻¹' Icc (v-δ) (v+δ))) :
    ContDiffOn ℝ k f B := by
  apply contDiffOn_of_locally_contDiffOn
  intro p hp
  rcases lt_trichotomy p.2 v with h | h | h
  · exact ⟨_, isOpen_Iio.preimage continuous_snd, h, hL⟩
  · refine ⟨Prod.snd ⁻¹' Ioo (v-δ) (v+δ), isOpen_Ioo.preimage continuous_snd, ?_,
      hBand.mono (fun _ hx => ⟨hx.1,hx.2.1.le,hx.2.2.le⟩)⟩
    exact ⟨by linarith only [h,hδ],by linarith only [h,hδ]⟩
  · exact ⟨_, isOpen_Ioi.preimage continuous_snd, h, hR⟩

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4). The matching band
and both open classical sides yield a classical solution on the entire
prescribed first strip. Both seam endpoints and every indicated
within-domain jet have limits in that whole-strip solution. -/
theorem seamC3S1_prescribedWholeStripWithLocalRadius
    {c Λ uIn : ℝ} (hΛ : Λ < 0) (hc : c ≠ 0) (hIn : uIn < 0)
    (hCut : |uIn| < (curveCoeffEps c Λ 0)^(-(1 / (c^2+1)))) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
    let v := uEps ε
    let G := regionIEps uIn v c Λ ε
    let B := firstStrip c Λ uIn ε
    ∀ {Ω r φ : ℝ × ℝ → ℝ},
    IsDoubleNullSolution 2 Λ (G ∪ B) Ω r φ →
    IsDoubleNullSolution 3 Λ G Ω r φ →
    (∃ s m r₀ : ℝ, 0 < s ∧ inverseEpsilonCurve c Λ ε v < m ∧ m < v ∧ 0 < r₀ ∧
      ∀ p ∈ (G ∪ B) ∩ (Icc uIn m ×ˢ Icc (v-s) (v+s)), r₀ ≤ r p) →
    IsDoubleNullSolution 3 Λ (B ∩ Prod.snd ⁻¹' Iio v) Ω r φ →
    IsDoubleNullSolution 3 Λ (B ∩ Prod.snd ⁻¹' Ioi v) Ω r φ →
    IsDoubleNullSolution 3 Λ B Ω r φ ∧ ∃ δ > 0,
      let Q := B ∩ Prod.snd ⁻¹' Icc (v-δ) (v+δ)
      let L := fun p => Real.log (Ω p)
      B ∩ Prod.snd ⁻¹' {v} ⊆ Q ∧
      ∀ A ⊆ Q, UniqueDiffOn ℝ A → ∀ p ∈ B ∩ Prod.snd ⁻¹' {v},
        (∀ i j : ℕ, i+j ≤ 3 →
          Filter.Tendsto ((partialU A)^[i] ((partialV A)^[j] φ)) (𝓝[A] p)
            (𝓝 (((partialU B)^[i] ((partialV B)^[j] φ)) p)) ∧
          Filter.Tendsto ((partialU A)^[i] ((partialV A)^[j] L)) (𝓝[A] p)
            (𝓝 (((partialU B)^[i] ((partialV B)^[j] L)) p))) ∧
        (∀ i j : ℕ, i+j ≤ 4 →
          Filter.Tendsto ((partialU A)^[i] ((partialV A)^[j] r)) (𝓝[A] p)
            (𝓝 (((partialU B)^[i] ((partialV B)^[j] r)) p))) := by
  obtain ⟨ε₀,hε₀,hLocal⟩ := seamC3S1_classicalOnLocalRadiusBand hΛ hc hIn hCut
  refine ⟨ε₀,hε₀,?_⟩
  intro ε hε v G B Ω r φ hCommon hRegion hr hLeft hRight
  obtain ⟨δ,hδ,hCover,hBand,hTraces⟩ :=
    hLocal ε hε hCommon hRegion hr hLeft hRight
  let Q := B ∩ Prod.snd ⁻¹' Icc (v-δ) (v+δ)
  have hQB : Q ⊆ B := inter_subset_left
  have hQ : UniqueDiffOn ℝ Q := hBand.2.1
  have hB : UniqueDiffOn ℝ B := by
    intro p hp
    rcases lt_trichotomy p.2 v with h | h | h
    · exact (hLeft.2.1 p ⟨hp,h⟩).mono inter_subset_left
    · exact (hQ p (hCover ⟨hp,h⟩)).mono hQB
    · exact (hRight.2.1 p ⟨hp,h⟩).mono inter_subset_left
  have hC2 := Model2.isDoubleNullSolution_mono hCommon (subset_union_right : B ⊆ G ∪ B) hB
  have hΩ := firstStrip_contDiffOn_of_band hδ hLeft.2.2.1 hRight.2.2.1 hBand.2.2.1
  have hR := firstStrip_contDiffOn_of_band hδ hLeft.2.2.2.1 hRight.2.2.2.1 hBand.2.2.2.1
  have hφ := firstStrip_contDiffOn_of_band hδ hLeft.2.2.2.2.1 hRight.2.2.2.2.1 hBand.2.2.2.2.1
  have hL := hΩ.log (fun p hp => (hC2.2.2.2.2.2.1 p hp).ne')
  refine ⟨⟨by norm_num,hB,hΩ,hR,hφ,hC2.2.2.2.2.2⟩,δ,hδ,hCover,?_⟩
  intro A hAQ hA p hp
  have hpQ := hCover hp
  obtain ⟨hTrace3,hTrace4⟩ := hTraces A hAQ hA p hp
  have hJet {f : ℝ × ℝ → ℝ} (i j : ℕ) (hf : ContDiffOn ℝ (i+j : ℕ) f B) :
      ((partialU Q)^[i] ((partialV Q)^[j] f)) p =
        ((partialU B)^[i] ((partialV B)^[j] f)) p :=
    mainNoncollapsing_mixedJetRestrict hQB hQ hB i j hf hpQ
  refine ⟨fun i j hij => ⟨?_,?_⟩,fun i j hij => ?_⟩
  · rw [← hJet i j (hφ.of_le (by exact_mod_cast hij))]
    exact (hTrace3 i j hij).1
  · rw [← hJet i j (hL.of_le (by exact_mod_cast hij))]
    exact (hTrace3 i j hij).2
  · rw [← hJet i j (hR.of_le (by exact_mod_cast hij))]
    exact hTrace4 i j hij

end CriticalCollapse.NonColl
