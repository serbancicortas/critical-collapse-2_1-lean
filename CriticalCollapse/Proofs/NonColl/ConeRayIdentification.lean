module

public import CriticalCollapse.Proofs.NonColl.SourceNeighbourhood
public import CriticalCollapse.Proofs.NonColl.SourceDefinition

@[expose] public section
namespace CriticalCollapse.NonColl
open Set CentreExt Loc4 Loc4b LocRi191 Gcc258
open scoped ContDiff

/-- Graph node P:non-collapsing-data-definition#local-existence-near-corner
(Definition 6.1, Ray v): the full characteristic tuple determines its
positive physical lapse on the interior vertex interval. Restriction
of the full-cone Ray constraint and the radius/scalar prescriptions
produce the exact source lapse ODE; it is not an extra premise. -/
theorem nonCollapsingDataDefinition_coneRayIdentification
    {t b X ε : ℝ} {r φ : ℝ → ℝ} {XL : ℝ → ℝ × ℝ × ℝ}
    (htb : t < b) (hbX : b ≤ X)
    (hXL : ContDiffOn ℝ 3 XL (Icc t X))
    (hrXL : ContDiffOn ℝ 4 (fun v => (XL v).1) (Icc t X))
    (hRay : ∀ v ∈ Icc t X, GtCore148.edgeRay (Icc t X) XL v = 0)
    (hrv : ∀ v ∈ Icc t b, 0 < derivWithin r (Icc t b) v)
    (hR : EqOn (fun v => (XL v).1) r (Icc t b))
    (hP : EqOn (fun v => (XL v).2.2) (fun v => (1-ε)*φ v) (Icc t b))
    (hL0 : (XL t).2.1 = 0) :
    ∃ w : ℝ → ℝ, ContDiffOn ℝ 3 w (Icc t b) ∧
      (∀ v ∈ Icc t b, 0 < w v) ∧ w t = 1 ∧
      (∀ v ∈ Icc t b,
        HasDerivWithinAt (fun s => Real.log ((w s)^2))
          ((derivWithin (derivWithin r (Icc t b)) (Icc t b) v +
            r v*((1-ε)*derivWithin φ (Icc t b) v)^2) /
              derivWithin r (Icc t b) v) (Icc t b) v) ∧
      (∀ v ∈ Icc t b, XL v = (r v,Real.log ((w v)^2),(1-ε)*φ v)) := by
  let I := Icc t b
  let J := Icc t X
  let L := fun v => (XL v).2.1
  have sub : I ⊆ J := Icc_subset_Icc le_rfl hbX
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc htb
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc (htb.trans_le hbX)
  have hL : ContDiffOn ℝ 3 L I := hXL.snd.fst.mono sub
  let w := fun v => Real.sqrt (Real.exp (L v))
  have hsquare (v : ℝ) : (w v)^2 = Real.exp (L v) :=
    Real.sq_sqrt (Real.exp_pos _).le
  have hlog (v : ℝ) : Real.log ((w v)^2) = L v := by
    rw [hsquare,Real.log_exp]
  have restrict (f : ℝ → ℝ) (j : ℕ) (hf : ContDiffOn ℝ j f J)
      (v : ℝ) (hv : v ∈ I) :
      iteratedDerivWithin j f I v = iteratedDerivWithin j f J v := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_subset sub hI hJ hf hv]
  refine ⟨w,hL.exp.sqrt (fun v _ => (Real.exp_pos (L v)).ne'),
    fun v _ => Real.sqrt_pos.2 (Real.exp_pos _),?_,?_,?_⟩
  · simp [w,L,hL0]
  · intro v hv
    have H := hRay v (sub hv)
    unfold GtCore148.edgeRay at H
    have r2 := restrict (fun v => (XL v).1) 2 (hrXL.of_le (by norm_num)) v hv
    have r1 := restrict (fun v => (XL v).1) 1 (hrXL.of_le (by norm_num)) v hv
    have l1 := restrict L 1 (hXL.snd.fst.of_le (by norm_num)) v hv
    have p1 := restrict (fun v => (XL v).2.2) 1 (hXL.snd.snd.of_le (by norm_num)) v hv
    simp only [iteratedDerivWithin_one] at r1 l1 p1
    have hr0 : (XL v).1 = r v := hR hv
    change _ - derivWithin L J v * _ + _ = 0 at H
    rw [← r2,← r1,← l1,← p1,
      iteratedDerivWithin_congr hR hv,derivWithin_congr hR (hR hv),
      derivWithin_congr hP (hP hv),derivWithin_const_mul_field,hr0] at H
    simp only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] at H
    have he : derivWithin L I v =
        (derivWithin (derivWithin r I) I v +
          r v*((1-ε)*derivWithin φ I v)^2) / derivWithin r I v :=
      (eq_div_iff (hrv v hv).ne').2 (by linarith [H])
    rw [← he]
    exact (hL.differentiableOn (by norm_num) v hv).hasDerivWithinAt.congr
      (fun s _ => hlog s) (hlog v)
  · intro v hv
    exact Prod.ext (hR hv) (Prod.ext (hlog v).symm (hP hv))

/-- Graph node P:non-collapsing-data-definition#local-existence-near-corner
(arXiv v1 L.2442): the full source cone and logarithmic centre data have a
C3 solution on a relative neighbourhood of every data point. The
physical lapse and its Ray ODE are extracted from the source tuple;
only its defining radius/scalar prescription and vertex normalization
are supplied. Corner compatibility and BN-07 are proved internally. -/
theorem nonCollapsingDataDefinition_fullConeNeighbourhood
    {a t b Λ c ε : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hat : a < t) (htb : t < b) (hb : b < 0) (hΛ : Λ < 0)
    (hc : c ≠ 0) (hε : 0 < ε) (hε2 : ε < 2)
    (hs : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (centreTriangle a b) Ω r φ)
    (hcs : HasCenterData (centreTriangle a b) (phiCenterLog c) Ω r φ)
    {X₂ : ℝ} {XL : ℝ → ℝ × ℝ × ℝ} (hbX : b ≤ X₂)
    (hXL : ContDiffOn ℝ 3 XL (Icc t X₂))
    (hrXL : ContDiffOn ℝ 4 (fun v => (XL v).1) (Icc t X₂))
    (hRay : ∀ v ∈ Icc t X₂, GtCore148.edgeRay (Icc t X₂) XL v = 0)
    (hrpos : ∀ v ∈ Ioc t X₂, 0 < (XL v).1)
    (hR : ∀ v ∈ Icc t b, (XL v).1 = r (t,v))
    (hP : ∀ v ∈ Icc t b, (XL v).2.2 = (1-ε)*φ (t,v))
    (hL0 : (XL t).2.1 = 0) :
    ∃ (N : Set (ℝ × ℝ)) (W R F : ℝ × ℝ → ℝ),
      IsBackwardSolution c ε Λ t N W R F
        (fun v => Real.exp (XL v).2.1) (fun v => (XL v).1) (fun v => (XL v).2.2) ∧
      ∀ p ∈ Geom.dataM a t X₂, N ∈ nhdsWithin p (Geom.kM a t X₂) := by
  have hm : MapsTo (fun v : ℝ => (t,v)) (Icc t b) (centreTriangle a b) :=
    fun v hv => ⟨hat.le,hv.1,hv.2⟩
  have hline : ContDiffOn ℝ ∞ (fun v : ℝ => (t,v)) (Icc t b) :=
    contDiffOn_const.prodMk contDiffOn_id
  have bg := hs 3 (by norm_num)
  have lower := LocPos.locexPos (bg.2.2.2.1.of_le (by norm_num)) hΛ.le
    bg.2.2.1.continuousOn (fun p hp => (bg.2.2.2.2.2.1 p hp).le)
    (fun p hp => (bg.2.2.2.2.2.2 p hp).2.1)
    (fun v hv => (hcs.1 (v,v) ⟨hv.1,le_rfl,hv.2⟩).2.mpr rfl)
    (fun v hv => (hcs.2 (v,v) ⟨hv.1,le_rfl,hv.2⟩ rfl).1)
  have hrv : ∀ v ∈ Icc t b, 0 < derivWithin (fun s => r (t,s)) (Icc t b) v := by
    intro v hv
    have H := nonCollapsingData_affineTraceJets bg.2.1 (uniqueDiffOn_Icc htb)
      (t,0) (0,1) (by simpa [MapsTo] using hm) 1
      (bg.2.2.2.1.of_le (by norm_num)) v hv
    have HH : derivWithin (fun s => r (t,s)) (Icc t b) v =
        partialV (centreTriangle a b) r (t,v) := by
      simpa [← partialV_eq_dirD,iteratedDerivWithin_one] using H
    rw [HH]
    linarith [(lower (t,v) (hm hv)).2.2.1]
  obtain ⟨w,hw,hwp,hw0,hODE,hInterior⟩ :=
    nonCollapsingDataDefinition_coneRayIdentification htb hbX hXL hrXL hRay hrv hR hP hL0
  exact nonCollapsingDataDefinition_sourceNeighbourhood
    hat htb hb hΛ hc hε hε2 hs hcs hw hwp hw0 hODE
    hbX hXL hrXL hRay hrpos hInterior

/-- Graph node P:non-collapsing-data-definition (arXiv v1 L.2427--2383,
VP-8): construct the maximal backward solution and glue to every
entire same-data future development from the full characteristic tuple.
Its physical lapse is identified internally from Ray v and normalization.
No supplied lapse, lapse ODE, corner solution or named predecessor
hypothesis is imposed. This is the double-null VP-8 conclusion. -/
theorem nonCollapsingDataDefinition_fullConeData
    {a t b Λ c ε : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hat : a < t) (htb : t < b) (hb : b < 0) (hΛ : Λ < 0)
    (hc : c ≠ 0) (hε : 0 < ε) (hε2 : ε < 2)
    (hs : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (centreTriangle a b) Ω r φ)
    (hcs : HasCenterData (centreTriangle a b) (phiCenterLog c) Ω r φ)
    {X₂ : ℝ} {XL : ℝ → ℝ × ℝ × ℝ} (hbX : b ≤ X₂)
    (hXL : ContDiffOn ℝ 3 XL (Icc t X₂))
    (hrXL : ContDiffOn ℝ 4 (fun v => (XL v).1) (Icc t X₂))
    (hRay : ∀ v ∈ Icc t X₂, GtCore148.edgeRay (Icc t X₂) XL v = 0)
    (hrpos : ∀ v ∈ Ioc t X₂, 0 < (XL v).1)
    (hR : ∀ v ∈ Icc t b, (XL v).1 = r (t,v))
    (hP : ∀ v ∈ Icc t b, (XL v).2.2 = (1-ε)*φ (t,v))
    (hL0 : (XL t).2.1 = 0) :
    ∃ m : BackwardDevelopment 3 Λ (Geom.kM a t X₂)
      (Geom.dataM a t X₂) centerLine (phiCenterLog ((1-ε)*c))
      (fun p => Real.exp (mixedDatum t (phiCenterLog ((1-ε)*c)) XL p).2.1)
      (fun p => (mixedDatum t (phiCenterLog ((1-ε)*c)) XL p).1)
      (fun p => (mixedDatum t (phiCenterLog ((1-ε)*c)) XL p).2.2),
      IsMaximalBackwardDevelopment m ∧
      m.domain = backwardUnionDomain 3 Λ (Geom.kM a t X₂)
        (Geom.dataM a t X₂) centerLine (phiCenterLog ((1-ε)*c))
        (fun p => Real.exp (mixedDatum t (phiCenterLog ((1-ε)*c)) XL p).2.1)
        (fun p => (mixedDatum t (phiCenterLog ((1-ε)*c)) XL p).1)
        (fun p => (mixedDatum t (phiCenterLog ((1-ε)*c)) XL p).2.2) ∧
      IsDoubleNullSolution 3 Λ m.domain m.lapse m.radius m.scalar ∧
      HasCenterData m.domain (phiCenterLog ((1-ε)*c)) m.lapse m.radius m.scalar ∧
      (∀ u ∈ Icc a t, m.scalar (u,u) = -((1-ε)*c) * Real.log (-u)) ∧
      (∀ v ∈ Icc t X₂,
        m.lapse (t,v) = Real.exp (XL v).2.1 ∧
        m.radius (t,v) = (XL v).1 ∧ m.scalar (t,v) = (XL v).2.2) ∧
      (∀ (D : Set (ℝ × ℝ)) (ΩF rF φF : ℝ × ℝ → ℝ) (aF : ℝ → ℝ),
        IsDoubleNullSolution 3 Λ D ΩF rF φF →
        HasCenterData D aF ΩF rF φF →
        (∃ O, IsOpen O ∧ D = O ∩ CentreExt.centreTriangle t X₂) →
        (∀ v ∈ Icc t X₂, (t,v) ∈ D ∧
          ΩF (t,v) = Real.exp (XL v).2.1 ∧
          rF (t,v) = (XL v).1 ∧ φF (t,v) = (XL v).2.2) →
        ∃ Ω r φ : ℝ × ℝ → ℝ,
          IsDoubleNullSolution 3 Λ (m.domain ∪ D) Ω r φ ∧
          EqOn Ω m.lapse m.domain ∧ EqOn Ω ΩF D ∧
          EqOn r m.radius m.domain ∧ EqOn r rF D ∧
          EqOn φ m.scalar m.domain ∧ EqOn φ φF D) := by
  have hm : MapsTo (fun v : ℝ => (t,v)) (Icc t b) (centreTriangle a b) :=
    fun v hv => ⟨hat.le,hv.1,hv.2⟩
  have hline : ContDiffOn ℝ ∞ (fun v : ℝ => (t,v)) (Icc t b) :=
    contDiffOn_const.prodMk contDiffOn_id
  have bg := hs 3 (by norm_num)
  have lower := LocPos.locexPos (bg.2.2.2.1.of_le (by norm_num)) hΛ.le
    bg.2.2.1.continuousOn (fun p hp => (bg.2.2.2.2.2.1 p hp).le)
    (fun p hp => (bg.2.2.2.2.2.2 p hp).2.1)
    (fun v hv => (hcs.1 (v,v) ⟨hv.1,le_rfl,hv.2⟩).2.mpr rfl)
    (fun v hv => (hcs.2 (v,v) ⟨hv.1,le_rfl,hv.2⟩ rfl).1)
  have hrv : ∀ v ∈ Icc t b, 0 < derivWithin (fun s => r (t,s)) (Icc t b) v := by
    intro v hv
    have H := nonCollapsingData_affineTraceJets bg.2.1 (uniqueDiffOn_Icc htb)
      (t,0) (0,1) (by simpa [MapsTo] using hm) 1
      (bg.2.2.2.1.of_le (by norm_num)) v hv
    have HH : derivWithin (fun s => r (t,s)) (Icc t b) v =
        partialV (centreTriangle a b) r (t,v) := by
      simpa [← partialV_eq_dirD,iteratedDerivWithin_one] using H
    rw [HH]
    linarith [(lower (t,v) (hm hv)).2.2.1]
  obtain ⟨w,hw,hwp,hw0,hODE,hInterior⟩ :=
    nonCollapsingDataDefinition_coneRayIdentification htb hbX hXL hrXL hRay hrv hR hP hL0
  exact nonCollapsingDataDefinition_sourceData
    hat htb hb hΛ hc hε hε2 hs hcs hw hwp hw0 hODE
    hbX hXL hrXL hRay hrpos hInterior

end CriticalCollapse.NonColl
