module

public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Proofs.RrChainC.WeightGeometry
public import CriticalCollapse.Proofs.RrChainB.CurveDevelopmentAgreement
public import CriticalCollapse.Proofs.LocRi191.Continuation
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

namespace CriticalCollapse.Cond

open Set Elem NCData Rrx294 RrChainA RrChainB RrChainC DoubleNull Geom LocRi191 GammaCe

set_option autoImplicit false

/-- Positive radius and outgoing slope on the matching curve propagate
through the physical first strip for negative cosmological constant. -/
theorem rrF1FA_radius_pos_of_matching {c Λ uIn eps : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hΛ : Λ < 0) (heps : 0 < eps)
    (hc : cEps c eps ≠ 0) :
    let S := firstStrip c Λ uIn eps
    let t := uEps eps
    let f := vCurveEps c Λ eps
    IsDoubleNullSolution 3 Λ S Ω r φ →
    (∀ x ∈ Icc uIn t, 0 < r (x,f x) ∧ 0 < partialV S r (x,f x)) →
    ∀ p ∈ S, 0 < r p := by
  intro S t f hSol hMatch
  have ht : t < 0 := uEps_neg heps
  have hTop : f t < 0 := vCurveEps_neg c Λ eps t hΛ hc ht
  have hMono := (rr64bW_curveStrictMono hΛ hc).monotoneOn
  have hS : ∀ p : ℝ × ℝ, p ∈ S ↔ p.1 ∈ Icc uIn t ∧ f p.1 ≤ p.2 ∧ p.2 ≤ f t := by
    intro p
    exact ⟨fun hp => ⟨⟨hp.1.1,hp.1.2.1⟩,hp.1.2.2.1,hp.2⟩,
      fun hp => ⟨⟨hp.1.1,hp.1.2,hp.2.1,hp.2.2.trans hTop.le⟩,hp.2.2⟩⟩
  let K := Icc uIn t ×ˢ Icc (f uIn) (f t)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hS' : S = K ∩ (fun p : ℝ × ℝ => f p.1 - p.2) ⁻¹' Iic 0 := by
    ext p
    rw [hS]
    constructor
    · rintro ⟨hp,hlo,hhi⟩
      exact ⟨⟨hp, (hMono ((hp.1.trans hp.2).trans ht.le) (hp.2.trans ht.le) hp.1).trans hlo,
        hhi⟩, sub_nonpos.mpr hlo⟩
    · rintro ⟨hp, hq⟩
      exact ⟨hp.1, sub_nonpos.mp hq, hp.2.2⟩
  have hf : Continuous f := by
    have hf' : f = fun x => -(curveCoeffEps c Λ eps * |x|^((cEps c eps)^2+2)) := by
      funext x
      exact rrP_curveFormula hc x
    rw [hf']
    exact (continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr (by positivity)))).neg
  have hCompact : IsCompact S := by
    rw [hS']
    exact ((hf.comp continuous_fst).sub continuous_snd).continuousOn.lowerSemicontinuousOn
      |>.isCompact_inter_preimage_Iic hK 0
  have hr : ContDiffOn ℝ 2 r S := hSol.2.2.2.1.of_le (by norm_num)
  have hrv := contDiffOn_partialV (n := 1) hr hSol.2.1
  have hSlope (p : ℝ × ℝ) (hp : p ∈ S)
      (hPast : ∀ q ∈ S, p.1 ≤ q.1 → q.2 ≤ p.2 → 0 ≤ r q) :
      0 < partialV S r p := by
    obtain ⟨hqNeg, hqV⟩ := rr64bW_inverseCurve hΛ hc (hp.2.trans_lt hTop)
    let q := inverseEpsilonCurve c Λ eps p.2
    have hpq : p.1 ≤ q := by
      by_contra! h
      exact (not_lt_of_ge hp.1.2.2.1) (hqV ▸
        rr64bW_curveStrictMono hΛ hc hqNeg.le (hp.1.2.1.trans ht.le) h)
    have hLine (x : ℝ) (hx : x ∈ Icc p.1 q) : (x,p.2) ∈ S :=
      rr64bW_segmentInStrip hΛ hc ht rfl hp.1 hp.2 hx
    have hDeriv (x : ℝ) (hx : x ∈ Icc p.1 q) :
        HasDerivWithinAt (fun y => partialV S r (y,p.2))
          (partialU S (partialV S r) (x,p.2)) (Icc p.1 q) x := by
      have hx' := hLine x hx
      exact (hrv.differentiableOn one_ne_zero _ hx').hasFDerivWithinAt.comp_hasDerivWithinAt x
        ((hasDerivWithinAt_id x _).prodMk (hasDerivWithinAt_const x _ p.2)) hLine
    have hAnti : AntitoneOn (fun x => partialV S r (x,p.2)) (Icc p.1 q) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (fun x hx => (hDeriv x hx).continuousWithinAt)
        (f' := fun x => partialU S (partialV S r) (x,p.2))
        (fun x hx => (hDeriv x (interior_subset hx)).mono interior_subset) ?_
      intro x hx
      have hx' := interior_subset hx
      have hm := hLine x hx'
      have hEq := (hSol.2.2.2.2.2.2 _ hm).2.1
      have hProd := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hΛ.le (hSol.2.2.2.2.2.1 _ hm).le)
        (hPast _ hm hx'.1 le_rfl)
      linarith only [hEq,hProd]
    have hqS := hLine q ⟨hpq,le_rfl⟩
    have hEnd := (hMatch q ((hS _).mp hqS).1).2
    change f q = p.2 at hqV
    rw [hqV] at hEnd
    exact hEnd.trans_le (hAnti ⟨le_rfl,hpq⟩ ⟨hpq,le_rfl⟩ hpq)
  intro p hp
  by_contra! hpBad
  let Z := S ∩ r ⁻¹' Iic 0
  have hZ : IsCompact Z :=
    hr.continuousOn.lowerSemicontinuousOn.isCompact_inter_preimage_Iic hCompact 0
  obtain ⟨p₀,hp₀,hMin⟩ := hZ.exists_isMinOn ⟨p,hp,hpBad⟩
    (continuous_snd.sub continuous_fst).continuousOn
  obtain ⟨hx,hLow,hHigh⟩ := (hS p₀).mp hp₀.1
  have hLine (v : ℝ) (hv : v ∈ Icc (f p₀.1) p₀.2) : (p₀.1,v) ∈ S :=
    (hS _).mpr ⟨hx,hv.1,hv.2.trans hHigh⟩
  have hDeriv (v : ℝ) (hv : v ∈ Icc (f p₀.1) p₀.2) :
      HasDerivWithinAt (fun y => r (p₀.1,y)) (partialV S r (p₀.1,v))
        (Icc (f p₀.1) p₀.2) v :=
    (hr.differentiableOn (by norm_num) _ (hLine v hv)).hasFDerivWithinAt.comp_hasDerivWithinAt v
      ((hasDerivWithinAt_const v _ p₀.1).prodMk (hasDerivWithinAt_id v _)) hLine
  have hInc : MonotoneOn (fun v => r (p₀.1,v)) (Icc (f p₀.1) p₀.2) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun v hv => (hDeriv v hv).continuousWithinAt)
      (f' := fun v => partialV S r (p₀.1,v))
      (fun v hv => (hDeriv v (interior_subset hv)).mono interior_subset) ?_
    intro v hv
    have hv' := interior_subset hv
    rw [interior_Icc] at hv
    have hvlt := hv.2
    refine (hSlope (p₀.1,v) (hLine v hv') (fun q hq hqu hqv => ?_)).le
    by_contra! hBad
    have h := hMin (show q ∈ Z from ⟨hq,hBad.le⟩)
    change p₀.2 - p₀.1 ≤ q.2 - q.1 at h
    linarith only [h,hqu,hqv,hvlt]
  have hpos := (hMatch p₀.1 hx).1.trans_le (hInc ⟨le_rfl,hLow⟩ ⟨hLow,le_rfl⟩ hLow)
  exact (not_lt_of_ge hp₀.2) hpos


private theorem centerData_congr {D : Set (ℝ × ℝ)} {F : ℝ → ℝ}
    {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (h : HasCenterData D F Ω r φ)
    (hΩ : EqOn Ω Ω' D) (hr : EqOn r r' D) (hφ : EqOn φ φ' D) :
    HasCenterData D F Ω' r' φ' := by
  refine ⟨fun p hp => ?_, fun p hp hdiag => ?_⟩
  · rw [← hr hp]
    exact h.1 p hp
  · rw [← partialV_congr hr hp, ← partialU_congr hφ hp, ← partialV_congr hφ hp,
      ← partialU_congr hΩ hp, ← partialV_congr hΩ hp, ← hφ hp, ← hΩ hp]
    exact h.2 p hp hdiag

/-- Compare two supplied first-strip fields using their Region I carriers.
The matching radius slope can be taken from the first-order development
estimates on one solution. The other solution inherits it from uniqueness
on Region I before any uniqueness theorem is applied on the first strip. -/
theorem rrF1FA_supplied_agreement
    {c Λ uIn eps : ℝ} {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (heps : 0 < eps) (hc : cEps c eps ≠ 0) (hu : uIn ≤ uEps eps) :
    let t := uEps eps
    let f := vCurveEps c Λ eps
    let I := regionIEps uIn t c Λ eps
    let S := firstStrip c Λ uIn eps
    let A := phiCenterLog (cEps c eps)
    ∀ (s s' : NonCollapsingSolutionData t (f t) eps Λ),
      I ∪ S = kM uIn t (f t) →
      (∀ x ∈ Icc uIn t, x < f x) →
      s.domainEps = I → s'.domainEps = I →
      EqOn Ω s.OmegaEpsSq I → EqOn r s.radiusEps I → EqOn φ s.phiEps I →
      EqOn Ω' s'.OmegaEpsSq I → EqOn r' s'.radiusEps I → EqOn φ' s'.phiEps I →
      HasCenterData I A Ω r φ → HasCenterData I A Ω' r' φ' →
      IsDoubleNullSolution 2 Λ (I ∪ S) Ω r φ →
      IsDoubleNullSolution 2 Λ (I ∪ S) Ω' r' φ' →
      IsDoubleNullSolution 3 Λ S Ω r φ →
      IsDoubleNullSolution 3 Λ S Ω' r' φ' →
      (∀ x ∈ Icc uIn t, 0 < partialV S r' (x,f x)) →
      (∀ v ∈ Icc t (f t), r (t,v) = r' (t,v)) →
      (∀ v ∈ Icc t (f t), φ (t,v) = φ' (t,v)) →
      EqOn Ω Ω' (I ∪ S) ∧ EqOn r r' (I ∪ S) ∧ EqOn φ φ' (I ∪ S) ∧
        ∀ v ∈ Icc t (f t), partialV s.domain s.radius (t,v) =
          partialV s'.domain s'.radius (t,v) := by
  intro t f I S A s s' hUnion hAbove hs hs' hΩ hr hφ hΩ' hr' hφ'
    hC hC' hSol hSol' hStrip hStrip' hSlope hRv hPv
  let K := kM uIn t (f t)
  have hI : UniqueDiffOn ℝ I := hs ▸ s.solutionEps.2.1
  have hCone (v : ℝ) (hv : v ∈ Icc t (f t)) : (t,v) ∈ I := ⟨hu,le_rfl,hv.1,hv.2⟩
  obtain ⟨hOsi,hRsi,hPsi,hJets⟩ := rr64A_prescribedCurveAgreement hΛ (uEps_neg heps)
    hu hs hs' (hs.symm ▸ centerData_congr hC hΩ hr hφ)
    (hs'.symm ▸ centerData_congr hC' hΩ' hr' hφ')
    (fun v hv => (hr (hCone v hv)).symm.trans ((hRv v hv).trans (hr' (hCone v hv))))
    (fun v hv => (hφ (hCone v hv)).symm.trans ((hPv v hv).trans (hφ' (hCone v hv))))
  have hEqΩ : EqOn Ω Ω' I := hΩ.trans (hOsi.trans hΩ'.symm)
  have hEqR : EqOn r r' I := hr.trans (hRsi.trans hr'.symm)
  have hEqφ : EqOn φ φ' I := hφ.trans (hPsi.trans hφ'.symm)
  have hIC (x : ℝ) (hx : x ∈ Icc uIn t) : (x,f x) ∈ I :=
    ⟨hx.1,hx.2,(hAbove x hx).le,le_rfl⟩
  have hSC (x : ℝ) (hx : x ∈ Icc uIn t) : (x,f x) ∈ S := by
    have hTop := (rr64bW_curveStrictMono hΛ hc).monotoneOn
      (hx.2.trans (uEps_neg heps).le) (uEps_neg heps).le hx.2
    have hv := vCurveEps_neg c Λ eps t hΛ hc (uEps_neg heps)
    exact ⟨⟨hx.1,hx.2,le_rfl,hTop.trans hv.le⟩,hTop⟩
  have posI {O R P : ℝ × ℝ → ℝ} (h : HasCenterData I A O R P)
      (q : ℝ × ℝ) (hq : q ∈ I) (hOff : q ∉ centerLine) : 0 < R q :=
    lt_of_le_of_ne (h.1 q hq).1 (fun hzero => hOff ((h.1 q hq).2.mp hzero.symm))
  have hRad := rrF1FA_radius_pos_of_matching hΛ heps hc hStrip (fun x hx => by
    have hi := hIC x hx
    have hS := hSC x hx
    have hder := hSol.2.2.2.1.differentiableOn (by norm_num) _ (Or.inl hi)
    have hder' := hSol'.2.2.2.1.differentiableOn (by norm_num) _ (Or.inl hi)
    have hRead := (Model2.partialV_subset subset_union_right hStrip.2.1 hS hder).trans
      (Model2.partialV_subset subset_union_left hI hi hder).symm
    have hRead' := (Model2.partialV_subset subset_union_right hStrip'.2.1 hS hder').trans
      (Model2.partialV_subset subset_union_left hI hi hder').symm
    refine ⟨posI hC _ hi (hAbove x hx).ne, ?_⟩
    rw [hRead, partialV_congr hEqR hi, ← hRead']
    exact hSlope x hx)
  have hRad' := rrF1FA_radius_pos_of_matching hΛ heps hc hStrip' (fun x hx =>
    ⟨posI hC' _ (hIC x hx) (hAbove x hx).ne, hSlope x hx⟩)
  have hAxis (q : ℝ × ℝ) (hq : q ∈ K) (hdiag : q.1 = q.2) : q ∈ I := by
    refine ⟨hq.1,hq.2.1,hdiag.le,?_⟩
    rw [← hdiag]
    exact (hAbove q.1 ⟨hq.1,hq.2.1⟩).le
  have hData (q : ℝ × ℝ) (hq : q ∈ dataM uIn t (f t)) : q ∈ I := by
    rcases hq with ⟨hd,hl,hh⟩ | ⟨hd,hl,hh⟩
    · exact hAxis q ⟨hl,hh,hd.le,hd.symm.trans_le (hh.trans s.hab.le)⟩ hd
    · exact ⟨hu.trans_eq hd.symm,hd.le,hd.trans_le hl,by rw [hd]; exact hh⟩
  have hK : I ∪ S = K := hUnion
  have hDataK : dataM uIn t (f t) ⊆ K := by
    rw [← hK]
    exact fun q hq => Or.inl (hData q hq)
  let mkDev {O R P : ℝ × ℝ → ℝ}
      (hs : IsDoubleNullSolution 2 Λ (I ∪ S) O R P)
      (hc : HasCenterData I A O R P) (hp : ∀ q ∈ S, 0 < R q)
      (hod : EqOn O Ω' I) (hrd : EqOn R r' I) (hpd : EqOn P φ' I) :
      BackwardDevelopment 2 Λ K (dataM uIn t (f t)) centerLine A Ω' r' φ' := {
    domain := K
    lapse := O
    radius := R
    scalar := P
    sub := Subset.rfl
    relativeOpen := ⟨univ,isOpen_univ,(univ_inter K).symm⟩
    past := ⟨Subset.rfl,fun _ _ _ hq _ => hq⟩
    contains := hDataK
    solution := by rw [← hK]; exact hs
    data := ⟨fun q hq => hod (hData q hq),fun q hq => hrd (hData q hq),
      fun q hq => hpd (hData q hq)⟩
    positive := fun q hq hOff =>
      (show q ∈ I ∪ S by rw [hK]; exact hq).elim (fun hi => posI hc q hi hOff) (hp q)
    centre := by
      intro q hq
      have hi := hAxis q hq.1 hq.2
      have hsub : I ⊆ K := by rw [← hK]; exact subset_union_left
      have hd := hc.2 q hi hq.2
      refine ⟨(hc.1 q hi).2.mpr hq.2,?_,hd.2.2.2.2.1,hd.2.1⟩
      have hSolK : IsDoubleNullSolution 2 Λ K O R P := by rw [← hK]; exact hs
      exact (Model2.partialV_subset hsub hI hi
        (hSolK.2.2.2.1.differentiableOn (by norm_num) q hq.1)).symm.trans hd.1
  }
  let d := mkDev hSol hC hRad hEqΩ hEqR hEqφ
  let d' := mkDev hSol' hC' hRad' (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨heqO,heqR,heqP⟩ := (gtContU_mixed_of_nonempty hΛ d).1 d d'
  have hMem {q : ℝ × ℝ} (hq : q ∈ I ∪ S) : q ∈ d.domain ∩ d'.domain := by
    change q ∈ K ∩ K
    rw [← hK]
    exact ⟨hq,hq⟩
  exact ⟨fun _ hq => heqO (hMem hq),fun _ hq => heqR (hMem hq),
    fun _ hq => heqP (hMem hq),fun v hv => (hJets v hv).1⟩

end CriticalCollapse.Cond
