module

public import CriticalCollapse.Proofs.Bnc181.Main
public import CriticalCollapse.Proofs.Geom.BPast
public import CriticalCollapse.Proofs.Gt18p.DifferenceEquations
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Proofs.RrChainD.OutgoingTraceUniqueness
public import CriticalCollapse.Section3.PhiCenterLog

@[expose] public section

namespace CriticalCollapse.Cond

open Set Geom DoubleNull Gt18p GammaCe RrChainC RrChainD Rrx294 NCData Elem

set_option autoImplicit false

/-- In a mixed polygon with negative cosmological constant, a positive
outgoing radius slope on the right cone and the centre excludes a first
nonpositive slope ordered by the gap of the two null coordinates. -/
theorem rr64B2_polygonRadiusPositive {uIn t X Λ : ℝ} (hΛ : Λ < 0)
    {Ω r φ : ℝ × ℝ → ℝ} :
    let Q := kM uIn t X
    IsDoubleNullSolution 2 Λ Q Ω r φ →
    (∀ s ∈ Icc uIn t, r (s,s) = 0 ∧ 0 < partialV Q r (s,s)) →
    (∀ v ∈ Icc t X, 0 < partialV Q r (t,v)) →
    (∀ p ∈ Q, 0 < partialV Q r p) ∧ (∀ p ∈ Q, p.1 < p.2 → 0 < r p) := by
  intro Q hSol hCentre hCone
  let rv := partialV Q r
  have hr := hSol.2.2.2.1
  have hrv : ContDiffOn ℝ 1 rv Q :=
    contDiffOn_partialV (hr.of_le (by norm_num)) hSol.2.1
  have hIncreasing (p : ℝ × ℝ) (hp : p ∈ Q)
      (hSlope : ∀ v ∈ Ioo p.1 p.2, 0 < rv (p.1,v)) (hlt : p.1 < p.2) : 0 < r p := by
    have hm : MapsTo (fun v => (p.1,v)) (Icc p.1 p.2) Q := fun _ hv =>
      ⟨hp.1, hp.2.1, hv.1, hv.2.trans hp.2.2.2⟩
    have hd : ContinuousOn (fun v => r (p.1,v)) (Icc p.1 p.2) :=
      hr.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hm
    have hMono : StrictMonoOn (fun v => r (p.1,v)) (Icc p.1 p.2) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hd
      intro v hv
      rw [interior_Icc] at hv
      have hvd := hasDerivWithinAt_sliceV
        (hr.differentiableOn (by norm_num) _ (hm (Ioo_subset_Icc_self hv))) hm
      rw [(hvd.hasDerivAt (Icc_mem_nhds hv.1 hv.2)).deriv]
      exact hSlope v hv
    have hInc := hMono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
    change r (p.1,p.1) < r p at hInc
    rwa [(hCentre p.1 ⟨hp.1, hp.2.1⟩).1] at hInc
  have hPositive : ∀ p ∈ Q, 0 < rv p := by
    intro p hp
    by_contra! hpBad
    let Z := Q ∩ rv ⁻¹' Iic 0
    have hZ : IsCompact Z :=
      hrv.continuousOn.lowerSemicontinuousOn.isCompact_inter_preimage_Iic (isCompact_kM _ _ _) 0
    let gap := fun q : ℝ × ℝ => q.2-q.1
    have hGap : Continuous gap := continuous_snd.sub continuous_fst
    obtain ⟨q, hq, hMin⟩ := hZ.exists_isMinOn ⟨p, hp, hpBad⟩ hGap.continuousOn
    have hqQ : q ∈ Q := hq.1
    have hEarly (x : ℝ × ℝ) (hx : x ∈ Q) (h : gap x < gap q) : 0 < rv x := by
      by_contra! hbad
      exact (not_le_of_gt h) (hMin ⟨hx, hbad⟩)
    have hNonneg (x : ℝ × ℝ) (hx : x ∈ Q) (hg : gap x ≤ gap q) : 0 ≤ r x := by
      rcases hx.2.2.1.lt_or_eq with hlt | heq
      · refine (hIncreasing x hx (fun v hv => ?_) hlt).le
        exact hEarly (x.1,v) ⟨hx.1, hx.2.1, hv.1.le, hv.2.le.trans hx.2.2.2⟩
          ((sub_lt_sub_right hv.2 x.1).trans_le hg)
      · rw [show x = (x.1,x.1) from Prod.ext rfl heq.symm]
        exact (hCentre x.1 ⟨hx.1, hx.2.1⟩).1.ge
    let w := min t q.2
    have hqw : q.1 ≤ w := le_min hqQ.2.1 hqQ.2.2.1
    have hm : MapsTo (fun x => (x,q.2)) (Icc q.1 w) Q := fun _ hx =>
      ⟨hqQ.1.trans hx.1, hx.2.trans (min_le_left _ _), hx.2.trans (min_le_right _ _), hqQ.2.2.2⟩
    have hInt : (∫ x in q.1..w, -partialU Q rv (x,q.2)) ≥ 0 := by
      apply intervalIntegral.integral_nonneg hqw
      intro x hx
      have hX := hm hx
      have hrNonneg := hNonneg (x,q.2) hX (sub_le_sub_left hx.1 q.2)
      have he := (hSol.2.2.2.2.2.2 (x,q.2) hX).2.1
      have hl : Λ * Ω (x,q.2) * r (x,q.2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hΛ.le (hSol.2.2.2.2.2.1 _ hX).le) hrNonneg
      change 2 * partialU Q rv (x,q.2) = _ at he
      linarith only [he, hl]
    rw [intervalIntegral.integral_neg, integral_partialU hqw hSol.2.1 hrv hm] at hInt
    have hwPos : 0 < rv (w,q.2) := by
      rcases le_total t q.2 with h | h
      · simpa only [w, min_eq_left h] using hCone q.2 ⟨h, hqQ.2.2.2⟩
      · simpa only [w, min_eq_right h] using (hCentre q.2 ⟨hqQ.1.trans hqQ.2.2.1, h⟩).2
    exact (not_le_of_gt (hwPos.trans_le (by linarith only [hInt]))) hq.2
  exact ⟨hPositive, fun p hp hlt => hIncreasing p hp
    (fun v hv => hPositive (p.1,v) ⟨hp.1, hp.2.1, hv.1.le, hv.2.le.trans hp.2.2.2⟩) hlt⟩

/-- Coverage by the mixed polygon identifies the union and puts every
centre point of the polygon inside Region I. -/
theorem rr64B2_polygonGeometry {c Λ uIn eps : ℝ} (hX : epsilonSeam c Λ eps < 0) :
    let t := uEps eps
    let X := epsilonSeam c Λ eps
    let G := regionIEps uIn t c Λ eps
    let B := firstStrip c Λ uIn eps
    let Q := kM uIn t X
    G ⊆ Q → B ⊆ Q →
    G ∪ B = Q ∧ ∀ s ∈ Icc uIn t, (s,s) ∈ Q → (s,s) ∈ G := by
  intro t X G B Q hG hB
  refine ⟨(union_subset hG hB).antisymm ?_, ?_⟩
  · intro p hp
    rcases le_total p.2 (vCurveEps c Λ eps p.1) with h | h
    · exact Or.inl ⟨hp.1, hp.2.1, hp.2.2.1, h⟩
    · exact Or.inr ⟨⟨hp.1, hp.2.1, h, hp.2.2.2.trans hX.le⟩, hp.2.2.2⟩
  · intro s hs hsQ
    refine ⟨hs.1, hs.2, le_rfl, ?_⟩
    by_contra! h
    have hv := h.le.trans hsQ.2.2.2
    have hpB : (s,vCurveEps c Λ eps s) ∈ B := ⟨⟨hs.1, hs.2, le_rfl, hv.trans hX.le⟩, hv⟩
    exact h.not_ge (hB hpB).2.2.1

/-- On a covered polygon, compatible supplied and constructed fields
agree in the physical chart. The comparison uses the C² uniqueness
theorem and obtains the supplied radius positivity from the field equation. -/
theorem rr64B2_physicalAgreement {c Λ uIn eps : ℝ}
    (hX : epsilonSeam c Λ eps < 0)
    {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ} :
    let t := uEps eps
    let X := epsilonSeam c Λ eps
    let G := regionIEps uIn t c Λ eps
    let B := firstStrip c Λ uIn eps
    let Q := kM uIn t X
    let a := phiCenterLog (cEps c eps)
    ∀ (D E : NonCollapsingSolutionData t X eps Λ),
    G ⊆ Q → B ⊆ Q → Λ < 0 →
    IsDoubleNullSolution 2 Λ (G ∪ B) Ω r φ → IsDoubleNullSolution 2 Λ Q Ω' r' φ' →
    HasCenterData G a Ω r φ → HasCenterData G a Ω' r' φ' →
    D.domainEps = G → E.domainEps = G →
    EqOn Ω D.OmegaEpsSq G → EqOn r D.radiusEps G → EqOn φ D.phiEps G →
    EqOn Ω' E.OmegaEpsSq G → EqOn r' E.radiusEps G → EqOn φ' E.phiEps G →
    (∀ v ∈ Icc t X, r (t,v) = r' (t,v) ∧ φ (t,v) = φ' (t,v)) →
    EqOn Ω Ω' Q ∧ EqOn r r' Q ∧ EqOn φ φ' Q := by
  intro t X G B Q a D E hG hB hΛ hSol hSol' hC hC' hD hE hΩ hr hφ hΩ' hr' hφ' hTrace
  obtain ⟨hUnion, hDiag⟩ := rr64B2_polygonGeometry (uIn := uIn) hX hG hB
  change G ∪ B = Q at hUnion
  have hSolQ : IsDoubleNullSolution 2 Λ Q Ω r φ := by
    rw [← hUnion]
    exact hSol
  have hGUnique : UniqueDiffOn ℝ G := hD ▸ D.solutionEps.2.1
  have hVertex : (t,t) ∈ G := hD ▸ D.coneEps t ⟨le_rfl, D.hab.le⟩
  have hu : uIn < t := by
    by_contra! hu
    have hEq : uIn = t := le_antisymm hVertex.1 hu
    have hd : HasFDerivWithinAt (fun p : ℝ × ℝ => p.1) (0 : (ℝ × ℝ) →L[ℝ] ℝ) G (t,t) := by
      apply (hasFDerivWithinAt_const (𝕜 := ℝ) t (t,t) G).congr
      · intro p hp
        exact le_antisymm hp.2.1 (hEq ▸ hp.1)
      · rfl
    have he := (hGUnique (t,t) hVertex).eq (hasFDerivAt_fst (p := (t,t))).hasFDerivWithinAt hd
    have hv := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1,0)) he
    norm_num at hv
  have hCentres (s : ℝ) (hs : s ∈ Icc uIn t) : (s,s) ∈ G :=
    hDiag s hs ⟨hs.1, hs.2, le_rfl, hs.2.trans D.hab.le⟩
  have centre {Ω r φ : ℝ × ℝ → ℝ} (hSol : IsDoubleNullSolution 2 Λ Q Ω r φ)
      (hC : HasCenterData G a Ω r φ) (s : ℝ) (hs : s ∈ Icc uIn t) :
      r (s,s) = 0 ∧ partialV Q r (s,s) = 1/2 ∧ Ω (s,s) = 1 ∧ φ (s,s) = a s := by
    have hsG := hCentres s hs
    have h := hC.2 (s,s) hsG rfl
    have hv := Model2.partialV_subset hG hGUnique hsG
      (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hG hsG))
    exact ⟨(hC.1 (s,s) hsG).2.mpr rfl, hv.symm.trans h.1, h.2.2.2.2.1, h.2.1⟩
  have hConeD (v : ℝ) (hv : v ∈ Icc t X) : (t,v) ∈ G := hD ▸ D.coneEps v hv
  have hConeE (v : ℝ) (hv : v ∈ Icc t X) : (t,v) ∈ G := hE ▸ E.coneEps v hv
  have coneSlope {Ω r φ : ℝ × ℝ → ℝ} (hSol : IsDoubleNullSolution 2 Λ Q Ω r φ)
      (S : NonCollapsingSolutionData t X eps Λ) (hS : S.domainEps = G)
      (hr : EqOn r S.radiusEps G) (v : ℝ) (hv : v ∈ Icc t X) :
      0 < partialV Q r (t,v) := by
    have hvG : (t,v) ∈ G := hS ▸ S.coneEps v hv
    have hv₁ := Model2.partialV_subset hG hGUnique hvG
      (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hG hvG))
    have hv₂ := partialV_congr hr hvG
    rw [← hv₁, hv₂, ← hS, S.dRadius_eq hv]
    exact S.dRadius_pos v hv
  have hPos := (rr64B2_polygonRadiusPositive hΛ hSolQ
    (fun s hs => ⟨(centre hSolQ hC s hs).1, by rw [(centre hSolQ hC s hs).2.1]; norm_num⟩)
    (coneSlope hSolQ D hD hr)).2
  have hPos' := (rr64B2_polygonRadiusPositive hΛ hSol'
    (fun s hs => ⟨(centre hSol' hC' s hs).1, by rw [(centre hSol' hC' s hs).2.1]; norm_num⟩)
    (coneSlope hSol' E hE hr')).2
  have hLapse := strip2G_outgoingLapse_unique D.hab D.solutionEps E.solutionEps D.coneEps E.coneEps
    (fun v hv => (hr (hConeD v hv)).symm.trans ((hTrace v hv).1.trans (hr' (hConeE v hv))))
    (fun v hv => (hφ (hConeD v hv)).symm.trans ((hTrace v hv).2.trans (hφ' (hConeE v hv))))
    (fun v hv => (E.dRadius_eq hv).symm ▸ E.dRadius_pos v hv)
    (D.OmegaEps_vertex.trans E.OmegaEps_vertex.symm)
  exact Bnc181.bnc04p_core hΛ hu D.hab hSolQ hSol'
    (fun p hp hne => hPos p hp (lt_of_le_of_ne hp.2.2.1 hne))
    (fun p hp hne => hPos' p hp (lt_of_le_of_ne hp.2.2.1 hne))
    (fun s hs => (centre hSolQ hC s hs).1) (fun s hs => (centre hSol' hC' s hs).1)
    (fun s hs => (centre hSolQ hC s hs).2.1) (fun s hs => (centre hSol' hC' s hs).2.1)
    (fun s hs => (centre hSolQ hC s hs).2.2.1) (fun s hs => (centre hSol' hC' s hs).2.2.1)
    (fun s hs => (centre hSolQ hC s hs).2.2.2) (fun s hs => (centre hSol' hC' s hs).2.2.2)
    (fun v hv => ⟨(hΩ (hConeD v hv)).trans ((hLapse v hv).trans (hΩ' (hConeE v hv)).symm), hTrace v hv⟩)

end CriticalCollapse.Cond
