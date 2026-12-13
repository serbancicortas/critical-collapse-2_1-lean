module

public import CriticalCollapse.Proofs.Rii283.CurveCalculus
public import CriticalCollapse.Proofs.Riixi300.RiiXi

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set MeasureTheory Filter Topology DoubleNull Riixi300

/-- RR-64-B1, closed matching interval in RII-XI (RII-MAIN-GAPS §4 L.111–129): regularity of the normalized
lapse on the solution carrier. The curve projection stays in that carrier; derivatives
are taken there, including when the integration rectangle has zero area. -/
lemma logXi_differentiableOnClosedPast {c Λ uIn t : ℝ} (hc : c ≠ 0) (ht : t < 0)
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hu : MapsTo Prod.fst D (Icc uIn t))
    (hcurve : MapsTo (fun u => (u, vCurve c Λ u)) (Icc uIn t) D)
    (hcv : ∀ u ∈ Icc uIn t, 0 < partialV D r (u, vCurve c Λ u))
    {p : ℝ × ℝ} (hp : p ∈ D) (hdv : 0 < partialV D r p) :
    let γ := Model2.renormLapse D Ω2 r
    let γC : ℝ → ℝ := fun t => γ (t, vCurve c Λ t)
    let ξ : ℝ × ℝ → ℝ := fun q => γ q / γC q.1
    0 < ξ p ∧ DifferentiableWithinAt ℝ ξ D p ∧
      DifferentiableWithinAt ℝ (fun q => Real.log (ξ q)) D p ∧
      partialV D (fun q => Real.log (ξ q)) p =
        partialV D (fun q => Real.log (γ q)) p := by
  intro γ γC ξ
  have hrv : ContDiffOn ℝ 2 (partialV D r) D :=
    DoubleNull.contDiffOn_partialV hSol.2.2.2.1 hSol.2.1
  have hγd : ∀ q ∈ D, partialV D r q ≠ 0 → DifferentiableWithinAt ℝ γ D q := by
    intro q hq hneq
    have hf : DifferentiableWithinAt ℝ Ω2 D q := hSol.2.2.1.differentiableOn (by norm_num) q hq
    have hg : DifferentiableWithinAt ℝ (partialV D r) D q := hrv.differentiableOn (by norm_num) q hq
    change DifferentiableWithinAt ℝ (fun t => Ω2 t / partialV D r t) D q
    rw [show (fun t => Ω2 t / partialV D r t) = (fun t => Ω2 t * (partialV D r t)⁻¹) by
      funext t; exact div_eq_mul_inv _ _]
    exact hf.mul (hg.inv hneq)
  have hγp : 0 < γ p := div_pos (hSol.2.2.2.2.2.1 p hp) hdv
  have hcp := hcurve (hu hp)
  have hγcp : 0 < γC p.1 :=
    div_pos (hSol.2.2.2.2.2.1 _ hcp) (hcv p.1 (hu hp))
  have hγCdiff : DifferentiableWithinAt ℝ γC (Icc uIn t) p.1 := by
    have hvc := (Riixi300.vCurve_hasDerivAt (Λ := Λ) hc ((hu hp).2.trans_lt ht)).hasDerivWithinAt (s := Icc uIn t)
    exact (hγd _ hcp (hcv _ (hu hp)).ne').comp p.1
      ((differentiableWithinAt_id).prodMk hvc.differentiableWithinAt) hcurve
  have hCd : DifferentiableWithinAt ℝ (fun q : ℝ × ℝ => γC q.1) D p :=
    hγCdiff.comp p differentiableWithinAt_fst hu
  have hξd : DifferentiableWithinAt ℝ ξ D p := by
    change DifferentiableWithinAt ℝ (fun q => γ q / γC q.1) D p
    rw [show (fun q => γ q / γC q.1) = (fun q => γ q * (γC q.1)⁻¹) by
      funext q; exact div_eq_mul_inv _ _]
    exact (hγd p hp hdv.ne').mul (hCd.inv hγcp.ne')
  have hξp : 0 < ξ p := div_pos hγp hγcp
  refine ⟨hξp, hξd, hξd.log hξp.ne', ?_⟩
  have hfst : HasFDerivWithinAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) D p :=
    hasFDerivAt_fst.hasFDerivWithinAt
  have hCder := ((hγCdiff.log hγcp.ne').hasDerivWithinAt).comp_hasFDerivWithinAt p hfst hu
  have hCzero : partialV D (fun q : ℝ × ℝ => Real.log (γC q.1)) p = 0 := by
    simpa [Function.comp_def] using partialV_eq_of_hasFDerivWithinAt hCder (hSol.2.1 p hp)
  have he : (fun q => Real.log (ξ q)) =ᶠ[𝓝[D] p]
      (fun q => Real.log (γ q) - Real.log (γC q.1)) := by
    have h1 := ((hγd p hp hdv.ne').continuousWithinAt.eventually (Ioi_mem_nhds hγp))
    have h2 := hCd.continuousWithinAt.eventually (Ioi_mem_nhds hγcp)
    filter_upwards [h1, h2] with q hq1 hq2
    exact Real.log_div hq1.ne' hq2.ne'
  have hfd := he.fderivWithin_eq_of_mem (𝕜 := ℝ) hp
  unfold partialV
  rw [hfd]
  change partialV D (fun q => Real.log (γ q) - Real.log (γC q.1)) p = _
  rw [partialV_sub (hSol.2.1 p hp) ((hγd p hp hdv.ne').log hγp.ne')
    (hCd.log hγcp.ne'), hCzero, sub_zero]
  rfl

/-- RR-64-B1, closed matching interval in RII-XI (RII-MAIN-GAPS §4 L.119–129): the curve chain rule supplies
the exact incoming logarithmic derivative at every curve point, including the initial
endpoint. This is the zero-area rectangle case of (4.2). -/
lemma logXi_curveOnClosedPast {c Λ uIn t : ℝ} (hc : c ≠ 0) (ht : t < 0) (hIn : uIn < t)
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hu : MapsTo Prod.fst D (Icc uIn t))
    (hcurve : MapsTo (fun u => (u, vCurve c Λ u)) (Icc uIn t) D)
    (hcv : ∀ u ∈ Icc uIn t, 0 < partialV D r (u, vCurve c Λ u))
    {u : ℝ} (hup : u ∈ Icc uIn t) (hr : 0 < r (u, vCurve c Λ u)) :
    let γ := Model2.renormLapse D Ω2 r
    let θ := Model2.renormDvPhi D r φ
    let ξ : ℝ × ℝ → ℝ := fun q => γ q / γ (q.1, vCurve c Λ q.1)
    partialV D (fun q => Real.log (ξ q)) (u, vCurve c Λ u) =
      θ (u, vCurve c Λ u) ^ 2 * partialV D r (u, vCurve c Λ u) ∧
    partialU D (fun q => Real.log (ξ q)) (u, vCurve c Λ u) =
      -(Riid288.curveK c Λ * (c ^ 2 + 2) * |u| ^ (c ^ 2 + 1)) *
        (θ (u, vCurve c Λ u) ^ 2 * partialV D r (u, vCurve c Λ u)) := by
  intro γ θ ξ
  have hp := hcurve hup
  obtain ⟨hξ, _, hlogd, hdv⟩ := logXi_differentiableOnClosedPast hc ht hSol hu hcurve hcv hp (hcv _ hup)
  have hdv' : partialV D (fun q => Real.log (ξ q)) (u, vCurve c Λ u) =
      θ (u, vCurve c Λ u) ^ 2 * partialV D r (u, vCurve c Λ u) := by
    rw [hdv]
    obtain ⟨h1, h2⟩ := Ident.pDvLogGamma hSol hp (hcv _ hup).ne' hr.le
    rw [h1, h2]
  refine ⟨hdv', ?_⟩
  have hd := hlogd.hasFDerivWithinAt.comp_hasDerivWithinAt u
    ((hasDerivWithinAt_id u (Icc uIn t)).prodMk
      (Riixi300.vCurve_hasDerivAt (Λ := Λ) hc (hup.2.trans_lt ht)).hasDerivWithinAt) hcurve
  have he : EqOn (fun t => Real.log (ξ (t, vCurve c Λ t))) (fun _ => (0 : ℝ)) (Icc uIn t) := by
    intro t ht
    have hγ : 0 < γ (t, vCurve c Λ t) :=
      div_pos (hSol.2.2.2.2.2.1 _ (hcurve ht)) (hcv _ ht)
    simp only [ξ, div_self hγ.ne', Real.log_one]
  have hzero := (hasDerivWithinAt_const u (Icc uIn t) (0 : ℝ)).congr he (he hup)
  have heq := (hd.derivWithin (uniqueDiffOn_Icc hIn u hup)).symm.trans
    (hzero.derivWithin (uniqueDiffOn_Icc hIn u hup))
  have hlin : fderivWithin ℝ (fun q => Real.log (ξ q)) D (u, vCurve c Λ u)
      (1, Riid288.curveK c Λ * (c ^ 2 + 2) * |u| ^ (c ^ 2 + 1)) =
      partialU D (fun q => Real.log (ξ q)) (u, vCurve c Λ u) +
      (Riid288.curveK c Λ * (c ^ 2 + 2) * |u| ^ (c ^ 2 + 1)) *
        partialV D (fun q => Real.log (ξ q)) (u, vCurve c Λ u) := by
    rw [show (1, Riid288.curveK c Λ * (c ^ 2 + 2) * |u| ^ (c ^ 2 + 1)) =
      (1, 0) + (Riid288.curveK c Λ * (c ^ 2 + 2) * |u| ^ (c ^ 2 + 1)) • ((0, 1) : ℝ × ℝ) by ext <;> simp]
    rw [map_add, map_smul]
    rfl
  change fderivWithin ℝ (fun q => Real.log (ξ q)) D (u, vCurve c Λ u)
    (1, Riid288.curveK c Λ * (c ^ 2 + 2) * |u| ^ (c ^ 2 + 1)) = 0 at heq
  rw [hlin, hdv'] at heq
  linarith


/-- RR-64-B1, closed matching interval in RII-XI (RII-MAIN-GAPS §4 L.111–129): exact equations (4.1)–(4.2)
on the ambient solution carrier, with the degenerate curve corner included. -/
theorem rr64b1_closedPastXiEquations {c Λ uIn t uTilde vTilde : ℝ} (hc : c ≠ 0) (hΛ : Λ < 0)
    (ht : t < 0) (hIn : uIn < t)
    (hTilde : (uTilde, vTilde) ∈ regionII c Λ uIn)
    (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ)
    (hSub : regionIIBootXi c Λ uIn uTilde vTilde ⊆ D)
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hu : MapsTo Prod.fst D (Icc uIn t))
    (hcurve : MapsTo (fun u => (u, vCurve c Λ u)) (Icc uIn t) D)
    (hcv : ∀ u ∈ Icc uIn t, 0 < partialV D r (u, vCurve c Λ u))
    (hr_pos : ∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde, 0 < r p)
    (hdvr_pos : ∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde, 0 < partialV D r p) :
    let E := regionIIBootXi c Λ uIn uTilde vTilde
    let γ := Model2.renormLapse D Ω2 r
    let θ := Model2.renormDvPhi D r φ
    let γC : ℝ → ℝ := fun u => γ (u, vCurve c Λ u)
    let rC : ℝ → ℝ := fun u => r (u, vCurve c Λ u)
    let ξ : ℝ × ℝ → ℝ := fun q => γ q / γC q.1
    ∀ p ∈ E,
      0 < γ p ∧ 0 < γC p.1 ∧ 0 < ξ p ∧
      partialV D (fun q => Real.log (ξ q)) p = θ p ^ 2 * partialV D r p ∧
      partialU D (fun q => θ q ^ 2 * partialV D r q) p =
        -(Λ / 2) * r p * γC p.1 * ξ p * (θ p ^ 2 * partialV D r p) -
          partialU D φ p * partialV D φ p ∧
      partialU D (fun q => Real.log (ξ q)) p =
        -(Riid288.curveK c Λ * (c ^ 2 + 2) * |p.1| ^ (c ^ 2 + 1)) *
            (θ (p.1, vCurve c Λ p.1) ^ 2 * partialV D r (p.1, vCurve c Λ p.1)) +
          (|Λ| / 2) * γC p.1 * (r p * ξ p - rC p.1) +
          ∫ v' in vCurve c Λ p.1..p.2,
            ((Λ / 2) * γ (p.1, v') * partialV D r (p.1, v') -
              partialU D φ (p.1, v') * partialV D φ (p.1, v')) ∧
      partialU D ξ p = ξ p * partialU D (fun q => Real.log (ξ q)) p := by
  intro E γ θ γC rC ξ p hp
  obtain ⟨hξp, hξd, hlogd, hdvγ⟩ := logXi_differentiableOnClosedPast hc ht hSol hu hcurve hcv
    (hSub hp) (hdvr_pos p hp)
  have hγp : 0 < γ p := div_pos (hSol.2.2.2.2.2.1 _ (hSub hp)) (hdvr_pos p hp)
  have hγCp : 0 < γC p.1 :=
    div_pos (hSol.2.2.2.2.2.1 _ (hcurve (hu (hSub hp)))) (hcv _ (hu (hSub hp)))
  have hdv : partialV D (fun q => Real.log (ξ q)) p = θ p ^ 2 * partialV D r p := by
    rw [hdvγ]
    obtain ⟨h1, h2⟩ := Ident.pDvLogGamma hSol (hSub hp) (hdvr_pos p hp).ne' (hr_pos p hp).le
    rw [h1, h2]
  have hduF : partialU D (fun q => θ q ^ 2 * partialV D r q) p =
      -(Λ / 2) * r p * γC p.1 * ξ p * (θ p ^ 2 * partialV D r p) -
        partialU D φ p * partialV D φ p := by
    have h2 := (Ident.pDuThetaEquations hSol (hSub hp) (hr_pos p hp) (hdvr_pos p hp).ne').2
    have hmul : γC p.1 * ξ p = γ p := mul_div_cancel₀ (γ p) hγCp.ne'
    rw [mul_assoc (-(Λ / 2) * r p) (γC p.1) (ξ p), hmul]
    dsimp [θ, Model2.renormDvPhi, γ, Model2.renormLapse] at h2 ⊢
    rw [h2]
    field_simp [(hdvr_pos p hp).ne', (Real.sqrt_pos.mpr (hr_pos p hp)).ne']
  have hchain : partialU D ξ p = ξ p * partialU D (fun q => Real.log (ξ q)) p := by
    have hh := partialU_eq_of_hasFDerivWithinAt
      ((Real.hasDerivAt_log hξp.ne').comp_hasFDerivWithinAt p hξd.hasFDerivWithinAt)
      (hSol.2.1 p (hSub hp))
    change partialU D (fun q => Real.log (ξ q)) p = (ξ p)⁻¹ * partialU D ξ p at hh
    rw [hh, ← mul_assoc, mul_inv_cancel₀ hξp.ne', one_mul]
  refine ⟨hγp, hγCp, hξp, hdv, hduF, ?_, hchain⟩
  by_cases hlt : uTilde < uCurve c Λ vTilde
  · have hEq := Riixi300.riiXi_exact_equations hc hΛ hTilde hlt D Ω2 r φ hSub hSol hr_pos hdvr_pos p hp
    have hEU := (Riixi300.regionIIBootXi_calculus hc hΛ hTilde hlt).1 p hp
    have hrst := (XiOde.partials_restrict hSub hEU hlogd).1
    rw [← hrst]
    exact hEq.2.2.2.2.2.1
  · have hle : uTilde ≤ uCurve c Λ vTilde :=
      (Riixi300.xi_vCurve_le_iff_le_uCurve hc hΛ hTilde.2.1 hTilde.2.2.2).1 hTilde.2.2.1
    have heq : uTilde = uCurve c Λ vTilde := le_antisymm hle (le_of_not_gt hlt)
    have hpu : p.1 = uTilde := le_antisymm (hp.2.2.1.trans_eq heq.symm) hp.2.1
    have hvc : vCurve c Λ p.1 = vTilde := by
      rw [hpu, heq, Riid288.vCurve_uCurve (sq_pos_of_ne_zero hc) hΛ hTilde.2.2.2]
    have hpv : p.2 = vCurve c Λ p.1 := by
      apply le_antisymm
      · exact hp.2.2.2.trans_eq hvc.symm
      · exact hp.1.2.2.1
    have hp_eq : p = (p.1, vCurve c Λ p.1) := Prod.ext rfl hpv
    have hcurveEq := (logXi_curveOnClosedPast hc ht hIn hSol hu hcurve hcv (hu (hSub hp))
      (by simpa only [← hp_eq] using hr_pos p hp)).2
    have hξone : ξ p = 1 := by
      dsimp [ξ, γC]
      conv_lhs => arg 1; rw [hp_eq]
      exact div_self hγCp.ne'
    have hrCeq : r p = rC p.1 := congrArg r hp_eq
    rw [hpv, intervalIntegral.integral_same, add_zero, hξone, mul_one, hrCeq, sub_self, mul_zero, add_zero]
    simpa only [← hp_eq] using hcurveEq


/-- RR-64-B1, closed matching interval in RII-XI (RII-MAIN-GAPS §4 L.124–129, L.153): ξ is C¹ and its
source-defined error I is continuous on the closed bootstrap domain, including a
zero-area domain. This supplies the regularity needed to integrate the exact ODE. -/
lemma rr64b1_closedPastXiRegularity {c Λ uIn t uTilde vTilde : ℝ} (hc : c ≠ 0) (hΛ : Λ < 0)
    (ht : t < 0) (hIn : uIn < t)
    (hTilde : (uTilde, vTilde) ∈ regionII c Λ uIn)
    (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ)
    (hSub : regionIIBootXi c Λ uIn uTilde vTilde ⊆ D)
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hu : MapsTo Prod.fst D (Icc uIn t))
    (hcurve : MapsTo (fun u => (u, vCurve c Λ u)) (Icc uIn t) D)
    (hcv : ∀ u ∈ Icc uIn t, 0 < partialV D r (u, vCurve c Λ u))
    (hr_pos : ∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde, 0 < r p)
    (hdvr_pos : ∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde, 0 < partialV D r p) :
    let E := regionIIBootXi c Λ uIn uTilde vTilde
    let γ := Model2.renormLapse D Ω2 r
    let _θ := Model2.renormDvPhi D r φ
    let γC : ℝ → ℝ := fun u => γ (u, vCurve c Λ u)
    let _rC : ℝ → ℝ := fun u => r (u, vCurve c Λ u)
    let ξ : ℝ × ℝ → ℝ := fun q => γ q / γC q.1
    ContDiffOn ℝ 1 ξ E ∧ ContinuousOn (fun q =>
      (ξ q - 1) * |q.1| ^ (1 - alphaC c) - (c ^ 2 + alphaC c) / |q.1| -
        partialU D (fun p => Real.log (ξ p)) q) E := by
  intro E γ θ γC rC ξ
  have hD_u := hSol.2.1
  have hr3 : ContDiffOn ℝ 3 r D := hSol.2.2.2.1
  have hr2 : ContDiffOn ℝ 2 r D := hr3.of_le (by norm_num)
  have hφ2 : ContDiffOn ℝ 2 φ D := hSol.2.2.2.2.1
  have hrv2 : ContDiffOn ℝ 2 (partialV D r) D := contDiffOn_partialV hr3 hD_u
  have hφv1 : ContDiffOn ℝ 1 (partialV D φ) D := contDiffOn_partialV hφ2 hD_u
  have hφu1 : ContDiffOn ℝ 1 (partialU D φ) D := contDiffOn_partialU hφ2 hD_u
  obtain ⟨hmem_curve, hγ_pos, hγC_pos, hξ_pos, hγ_cd, hvc_cd, hγC_cd, hξ_cd⟩ :=
    regionIIBootXi_xi_contDiffOn hc hΛ hTilde D Ω2 r φ hSub hSol hdvr_pos
  have hle : uTilde ≤ uCurve c Λ vTilde :=
    (xi_vCurve_le_iff_le_uCurve hc hΛ hTilde.2.1 hTilde.2.2.2).1 hTilde.2.2.1
  let F : ℝ × ℝ → ℝ := fun q => θ q ^ 2 * partialV D r q
  have hF_eq : EqOn F (fun q => r q * partialV D φ q ^ 2 / partialV D r q) E := by
    intro q hq
    dsimp [F, θ, Model2.renormDvPhi]
    have hr0 := hr_pos q hq
    have hrv0 := hdvr_pos q hq
    field_simp [hrv0.ne']
    rw [Real.sq_sqrt hr0.le]; ring
  have hF_cd : ContDiffOn ℝ 1 F E := by
    have hr1 : ContDiffOn ℝ 1 r E := (hr2.of_le (by norm_num)).mono hSub
    have hcd : ContDiffOn ℝ 1 (fun q => r q * partialV D φ q ^ 2 / partialV D r q) E :=
      (hr1.mul ((hφv1.mono hSub).pow 2)).div ((hrv2.of_le (by norm_num)).mono hSub)
        (fun q hq => (hdvr_pos q hq).ne')
    exact hcd.congr hF_eq

  have hcurve_cont : ContinuousOn (fun p : ℝ × ℝ => (p.1, vCurve c Λ p.1)) E :=
    continuousOn_fst.prodMk (hvc_cd.continuousOn.comp continuousOn_fst (fun q hq => ⟨hq.2.1, hq.2.2.1⟩))
  have hlo_cont : ContinuousOn (fun p : ℝ × ℝ => -(Riid288.curveK c Λ * (c ^ 2 + 2) * |p.1| ^ (c ^ 2 + 1))) E :=
    ((continuous_const.mul ((continuous_abs.comp continuous_fst).rpow_const
      (fun _ => Or.inr (by positivity)))).neg).continuousOn
  have hRHS_cont : ContinuousOn (fun p : ℝ × ℝ =>
      -(Riid288.curveK c Λ * (c ^ 2 + 2) * |p.1| ^ (c ^ 2 + 1)) *
          (θ (p.1, vCurve c Λ p.1) ^ 2 * partialV D r (p.1, vCurve c Λ p.1)) +
        (|Λ| / 2) * γC p.1 * (r p * ξ p - rC p.1) +
        ∫ v' in vCurve c Λ p.1..p.2,
          ((Λ / 2) * γ (p.1, v') * partialV D r (p.1, v') -
            partialU D φ (p.1, v') * partialV D φ (p.1, v'))) E :=
    ((hlo_cont.mul (hF_cd.continuousOn.comp hcurve_cont hmem_curve)).add
      ((continuousOn_const.mul hγC_cd.continuousOn).mul
        (((hr2.continuousOn.mono hSub).mul hξ_cd.continuousOn).sub
          ((hr2.continuousOn.mono hSub).comp hcurve_cont hmem_curve)))).add
      (continuousOn_boot_vertical_integral hc hΛ hTilde hle
        (((continuousOn_const.mul hγ_cd.continuousOn).mul (hrv2.continuousOn.mono hSub)).sub
          ((hφu1.continuousOn.mono hSub).mul (hφv1.continuousOn.mono hSub))))
  have hderivCont : ContinuousOn (partialU D (fun q => Real.log (ξ q))) E := by
    apply hRHS_cont.congr
    intro p hp
    exact (rr64b1_closedPastXiEquations hc hΛ ht hIn hTilde D Ω2 r φ hSub hSol hu hcurve hcv
      hr_pos hdvr_pos p hp).2.2.2.2.2.1
  refine ⟨hξ_cd, ?_⟩
  have hpow : ContinuousOn (fun q : ℝ × ℝ => |q.1| ^ (1 - alphaC c)) E :=
    continuousOn_fst.abs.rpow_const (fun p hp => Or.inl (abs_ne_zero.mpr hp.1.2.1.ne))
  have hdiv : ContinuousOn (fun q : ℝ × ℝ => (c ^ 2 + alphaC c) / |q.1|) E :=
    continuousOn_const.div continuousOn_fst.abs (fun p hp => abs_ne_zero.mpr hp.1.2.1.ne)
  exact (((hξ_cd.continuousOn.sub continuousOn_const).mul hpow).sub hdiv).sub hderivCont


end CriticalCollapse.RrChainD
