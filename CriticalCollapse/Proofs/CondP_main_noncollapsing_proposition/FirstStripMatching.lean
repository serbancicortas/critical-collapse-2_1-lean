module

public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.Prio12.MixedRegionICoverage
public import CriticalCollapse.Proofs.BnChainA.CommonCoordinate
public import CriticalCollapse.Proofs.RrChainC.StripInitialCoverage

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 GammaCe Geom LocRi191 RrChainC

set_option autoImplicit false

/-- Two mixed developments with the same terminal radius and scalar on
the first-strip cone agree throughout the lower domain when both cover it.
The centre normalization and Raychaudhuri give equality of the terminal
lapses before mixed-development uniqueness is applied. -/
theorem mainNoncollapsing_firstStripMatching {Λ a t v X : ℝ}
    (hΛ : Λ < 0) (hat : a < t) (htv : t < v) (hvX : v ≤ X)
    {centre : ℝ → ℝ} {ΩD rD φD ΩE rE φE : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a t X) (dataM a t X) centerLine centre ΩD rD φD)
    (e : BackwardDevelopment 3 Λ (kM a t v) (dataM a t v) centerLine centre ΩE rE φE)
    (hd : kM a t v ⊆ d.domain) (he : e.domain = kM a t v)
    (hSlope : ∀ w ∈ Icc t v, 0 < partialV e.domain e.radius (t, w))
    (hCone : ∀ w ∈ Icc t v,
      d.radius (t, w) = e.radius (t, w) ∧ d.scalar (t, w) = e.scalar (t, w)) :
    EqOn d.lapse e.lapse (kM a t v) ∧ EqOn d.radius e.radius (kM a t v) ∧
      EqOn d.scalar e.scalar (kM a t v) := by
  have hTop (w : ℝ) (hw : w ∈ Icc t v) : (t, w) ∈ kM a t v :=
    ⟨hat.le, le_rfl, hw.1, hw.2⟩
  have hVertex := hTop t ⟨le_rfl, htv.le⟩
  have hD := d.centre (t, t) ⟨hd hVertex, rfl⟩
  have hE := e.centre (t, t) ⟨he.symm ▸ hVertex, rfl⟩
  let trace : NonCollapsingSolutionData t v 0 Λ := {
    domain := e.domain
    domainEps := d.domain
    OmegaSq := e.lapse
    OmegaEpsSq := d.lapse
    radius := e.radius
    radiusEps := d.radius
    phi := e.scalar
    phiEps := d.scalar
    hab := htv
    solution := e.solution
    solutionEps := d.solution
    cone := fun w hw => he.symm ▸ hTop w hw
    coneEps := fun w hw => hd (hTop w hw)
    radius_data := fun w hw => (hCone w hw).1
    scalar_data := fun w hw => by simpa only [sub_zero, one_mul] using (hCone w hw).2
    dRadius_pos := hSlope
    Omega_vertex := hE.2.2.1
    OmegaEps_vertex := hD.2.2.1
    dRadius_vertex := hE.2.1 }
  have hLapse (w : ℝ) (hw : w ∈ Icc t v) : d.lapse (t, w) = e.lapse (t, w) := by
    have h := gammaFormulaOnCEps_of_solutionData trace hw
    have hDr := trace.dRadius_eq hw
    dsimp only [trace] at h hDr
    rw [hDr, sub_zero, one_pow, one_mul, zero_mul, zero_mul, add_zero] at h
    have hs := hSlope w hw
    exact (div_left_inj' hs.ne').mp (Real.log_injOn_pos
      (div_pos (d.solution.2.2.2.2.2.1 _ (hd (hTop w hw))) hs)
      (div_pos (e.solution.2.2.2.2.2.1 _ (he.symm ▸ hTop w hw)) hs) h)
  let d' := strip2B_restrictMixed hat htv hvX d
  have hd' : d'.domain = kM a t v := inter_eq_right.mpr hd
  have hData (p : ℝ × ℝ) (hp : p ∈ dataM a t v) :
      e.lapse p = d'.lapse p ∧ e.radius p = d'.radius p ∧ e.scalar p = d'.scalar p := by
    rcases hp with hp | hp
    · have h1 := d'.centre p ⟨hd'.symm ▸ ⟨hp.2.1, hp.2.2, hp.1.le,
        hp.1 ▸ hp.2.2.trans htv.le⟩, hp.1⟩
      have h2 := e.centre p ⟨e.contains (Or.inl hp), hp.1⟩
      exact ⟨h2.2.2.1.trans h1.2.2.1.symm, h2.1.trans h1.1.symm, h2.2.2.2.trans h1.2.2.2.symm⟩
    · obtain ⟨u,w⟩ := p
      obtain ⟨(rfl : u = t), hw⟩ := hp
      exact ⟨(hLapse w hw).symm, (hCone w hw).1.symm, (hCone w hw).2.symm⟩
  let e' : BackwardDevelopment 3 Λ (kM a t v) (dataM a t v) centerLine centre ΩD rD φD :=
    { domain := e.domain
      lapse := e.lapse
      radius := e.radius
      scalar := e.scalar
      sub := e.sub
      relativeOpen := e.relativeOpen
      past := e.past
      contains := e.contains
      solution := e.solution
      data := ⟨fun p hp => (hData p hp).1.trans (d'.data.1 hp),
        fun p hp => (hData p hp).2.1.trans (d'.data.2.1 hp),
        fun p hp => (hData p hp).2.2.trans (d'.data.2.2 hp)⟩
      positive := e.positive
      centre := e.centre }
  obtain ⟨hΩ, hr, hφ⟩ := gtContU_mixed_overlap hΛ d' e'
  have hMem {p : ℝ × ℝ} (hp : p ∈ kM a t v) : p ∈ d'.domain ∩ e'.domain :=
    ⟨hd'.symm ▸ hp, he.symm ▸ hp⟩
  exact ⟨fun p hp => hΩ (hMem hp), fun p hp => hr (hMem hp), fun p hp => hφ (hMem hp)⟩

/-- The Region I source coincides with any solution on the same Region I
carrier with the prescribed terminal radius, scalar, and centre data. -/
theorem mainNoncollapsing_regionIMatching_of_source
    {Λ a t c ε : ℝ} (hΛ : Λ < 0) (ht : t < 0) (hat : a ≤ t)
    {O R Φ r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (source : NonCollapsingSolutionData t (NCData.vCurveEps c Λ ε t) ε Λ) :
    let D := NCData.regionIEps a t c Λ ε
    source.domainEps = D →
    IsDoubleNullSolution 3 Λ D O R Φ →
    HasCenterData D F O R Φ →
    HasCenterData D F source.OmegaEpsSq source.radiusEps source.phiEps →
    EqOn source.radius r source.domain →
    EqOn source.phi φ source.domain →
    (∀ w ∈ Icc t (NCData.vCurveEps c Λ ε t), R (t,w) = r (t,w) ∧ Φ (t,w) = (1-ε) * φ (t,w)) →
    EqOn O source.OmegaEpsSq D ∧ EqOn R source.radiusEps D ∧ EqOn Φ source.phiEps D := by
  intro D hD hSol hCentre hCentre' hr hφ hTrace
  have hSource : IsDoubleNullSolution 3 Λ D source.OmegaEpsSq source.radiusEps source.phiEps :=
    hD ▸ source.solutionEps
  have hR (w : ℝ) (hw : w ∈ Icc t (NCData.vCurveEps c Λ ε t)) : R (t,w) = source.radiusEps (t,w) :=
    (hTrace w hw).1.trans ((source.radius_data w hw).trans (hr (source.cone w hw))).symm
  have hP (w : ℝ) (hw : w ∈ Icc t (NCData.vCurveEps c Λ ε t)) : Φ (t,w) = source.phiEps (t,w) :=
    (hTrace w hw).2.trans ((source.scalar_data w hw).trans
      (congrArg ((1-ε) * ·) (hφ (source.cone w hw)))).symm
  have hSlope (w : ℝ) (hw : w ∈ Icc t (NCData.vCurveEps c Λ ε t)) :
      0 < partialV D source.radiusEps (t,w) :=
    hD ▸ (source.dRadius_eq hw ▸ source.dRadius_pos w hw)
  have he := Prio12.rr64A_regionIPrescribedUniqueness hΛ ht hat source.hab
    hSol hSource hCentre hCentre' hR hP hSlope
  exact ⟨fun p hp => (he p hp).1,fun p hp => (he p hp).2.1,fun p hp => (he p hp).2.2⟩

/-- The structural clauses of the first-strip interface identify its
development with the full-width solution on the closed lower mixed domain.
The regional source gives the terminal slope directly. -/
theorem mainNoncollapsing_firstStripMatching_of_source
    {Λ a t v X ε : ℝ} (hΛ : Λ < 0) (hat : a < t) (htv : t < v) (hvX : v ≤ X)
    {centre : ℝ → ℝ} {ΩD rD φD ΩE rE φE r φ : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a t X) (dataM a t X) centerLine centre ΩD rD φD)
    (e : BackwardDevelopment 3 Λ (kM a t v) (dataM a t v) centerLine centre ΩE rE φE)
    (hd : kM a t v ⊆ d.domain) (he : kM a t v ⊆ e.domain)
    (source : NonCollapsingSolutionData t v ε Λ)
    (hr : EqOn e.radius source.radiusEps source.domainEps)
    (hφ : EqOn e.scalar source.phiEps source.domainEps)
    (hrBg : EqOn source.radius r source.domain)
    (hφBg : EqOn source.phi φ source.domain)
    (hTrace : ∀ w ∈ Icc t v, d.radius (t,w) = r (t,w) ∧ d.scalar (t,w) = (1-ε) * φ (t,w)) :
    e.domain = kM a t v ∧
    EqOn d.lapse e.lapse (kM a t v) ∧ EqOn d.radius e.radius (kM a t v) ∧
    EqOn d.scalar e.scalar (kM a t v) := by
  have hDomain := Subset.antisymm e.sub he
  have hE (w : ℝ) (hw : w ∈ Icc t v) : (t,w) ∈ e.domain := he ⟨hat.le,le_rfl,hw.1,hw.2⟩
  have hSlope (w : ℝ) (hw : w ∈ Icc t v) : 0 < partialV e.domain e.radius (t,w) := by
    have heD := trace_hasDerivWithinAt hE
      (e.solution.2.2.2.1.differentiableOn (by norm_num) _ (hE w hw))
    have hsD := trace_hasDerivWithinAt source.coneEps
      (source.solutionEps.2.2.2.1.differentiableOn (by norm_num) _ (source.coneEps w hw))
    have hEq := (uniqueDiffOn_Icc htv w hw).eq_deriv _ heD
      (hsD.congr_of_mem (fun x hx => hr (source.coneEps x hx)) hw)
    rw [hEq,source.dRadius_eq hw]
    exact source.dRadius_pos w hw
  refine ⟨hDomain,mainNoncollapsing_firstStripMatching hΛ hat htv hvX d e hd hDomain hSlope ?_⟩
  intro w hw
  obtain ⟨hR,hP⟩ := hTrace w hw
  rw [hr (source.coneEps w hw), hφ (source.coneEps w hw),
    source.radius_data w hw, source.scalar_data w hw,
    hrBg (source.cone w hw), hφBg (source.cone w hw)]
  exact ⟨hR,hP⟩

/-- Before the background matching curve, the common outgoing chart is the
inverse power chart. Therefore its terminal radius and scalar agree with
the prescribed paper-coordinate traces, and its seam derivative is the
frozen Jacobian. -/
theorem mainNoncollapsing_firstStripTrace {n : ℕ} (hn : 1 ≤ n)
    {a t v b V₀ ε : ℝ} (hat : a ≤ t) (htv : t < v) (hv : v < 0)
    (hSeam : b0Vchart n v ≤ b) (hb : b ≤ V₀)
    {K J : ℝ → ℝ} (hK : EqOn K (inverseOutgoingChart n) (Icc (b0VGamma n t) b))
    (hJ : ∀ V, HasDerivAt K (J V) V)
    {r φ rb φb rDev φDev : ℝ × ℝ → ℝ}
    (hr : EqOn (rb ∘ toUV n) r (b0D a)) (hφ : EqOn (φb ∘ toUV n) φ (b0D a))
    (hData : ∀ V ∈ Icc (b0VGamma n t) V₀,
      rDev (t, K V) = rb (t, V) ∧ φDev (t, K V) = (1 - ε) * φb (t, V)) :
    (∀ w ∈ Icc t v, rDev (t, w) = r (t, w) ∧ φDev (t, w) = (1 - ε) * φ (t, w)) ∧
      K (b0Vchart n v) = v ∧
      J (b0Vchart n v) = 2 * (n : ℝ) * |b0Vchart n v| ^ (2 * (n : ℝ) - 1) := by
  have ht := htv.trans hv
  have hMap (w : ℝ) (hw : w ∈ Icc t v) : b0Vchart n w ∈ Icc (b0VGamma n t) b :=
    ⟨(b0Vchart_le_iff hn ht (hw.2.trans_lt hv)).2 hw.1,
      ((b0Vchart_le_iff hn (hw.2.trans_lt hv) hv).2 hw.2).trans hSeam⟩
  have hKInv (w : ℝ) (hw : w ∈ Icc t v) : K (b0Vchart n w) = w :=
    (hK (hMap w hw)).trans (BnChainA.bnc01_power_inverse hn (hw.2.trans_lt hv))
  refine ⟨?_, hKInv v ⟨htv.le, le_rfl⟩, ?_⟩
  · intro w hw
    have hV := hMap w hw
    have hp : (t, w) ∈ b0D a := ⟨hat, hw.1, hw.2.trans_lt hv⟩
    have h := hData (b0Vchart n w) ⟨hV.1, hV.2.trans hb⟩
    rw [hKInv w hw] at h
    exact ⟨h.1.trans (hr hp), h.2.trans (congrArg ((1 - ε) * ·) (hφ hp))⟩
  · have hNontriv := ((b0Vchart_lt_iff hn ht hv).2 htv).trans_le hSeam
    have hV := hMap v ⟨htv.le, le_rfl⟩
    have he := (inverseOutgoingChart_hasDerivAt n (b0Vchart n v)).hasDerivWithinAt.congr
      (fun w hw => hK hw) (hK hV)
    have hEq := (uniqueDiffOn_Icc hNontriv _ hV).eq_deriv _ (hJ _).hasDerivWithinAt he
    rw [hEq, outgoingJacobian_sourceFormula n (b0Vchart_neg hv), Nat.cast_sub (by omega : 1 ≤ 2 * n)]
    norm_num

end CriticalCollapse.Cond
