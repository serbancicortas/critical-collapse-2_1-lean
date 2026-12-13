module

public import CriticalCollapse.Proofs.Riixi300.RiiXi
public import CriticalCollapse.Proofs.Rii283.CurveCalculus

@[expose] public section

namespace CriticalCollapse.Rii283.Xi

open Set MeasureTheory Filter Topology DoubleNull

/-- Graph node RII-XI (RII-MAIN-GAPS §4 L.111–129): regularity of the normalized
lapse on the solution carrier. The curve projection stays in that carrier; derivatives
are taken there, including when the integration rectangle has zero area. -/
lemma logXi_differentiable {c Λ uIn : ℝ} (hc : c ≠ 0)
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hu : MapsTo Prod.fst D (Ico uIn 0))
    (hcurve : MapsTo (fun t => (t, vCurve c Λ t)) (Ico uIn 0) D)
    (hcv : ∀ t ∈ Ico uIn 0, 0 < partialV D r (t, vCurve c Λ t))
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
  have hγCdiff : DifferentiableWithinAt ℝ γC (Ico uIn 0) p.1 := by
    have hvc := (Riixi300.vCurve_hasDerivAt (Λ := Λ) hc (hu hp).2).hasDerivWithinAt (s := Ico uIn 0)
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

/-- Graph node RII-XI (RII-MAIN-GAPS §4 L.119–129): the curve chain rule supplies
the exact incoming logarithmic derivative at every curve point, including the initial
endpoint. This is the zero-area rectangle case of (4.2). -/
lemma logXi_curve {c Λ uIn : ℝ} (hc : c ≠ 0)
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hu : MapsTo Prod.fst D (Ico uIn 0))
    (hcurve : MapsTo (fun t => (t, vCurve c Λ t)) (Ico uIn 0) D)
    (hcv : ∀ t ∈ Ico uIn 0, 0 < partialV D r (t, vCurve c Λ t))
    {u : ℝ} (hup : u ∈ Ico uIn 0) (hr : 0 < r (u, vCurve c Λ u)) :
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
  obtain ⟨hξ, _, hlogd, hdv⟩ := logXi_differentiable hc hSol hu hcurve hcv hp (hcv _ hup)
  have hdv' : partialV D (fun q => Real.log (ξ q)) (u, vCurve c Λ u) =
      θ (u, vCurve c Λ u) ^ 2 * partialV D r (u, vCurve c Λ u) := by
    rw [hdv]
    obtain ⟨h1, h2⟩ := Ident.pDvLogGamma hSol hp (hcv _ hup).ne' hr.le
    rw [h1, h2]
  refine ⟨hdv', ?_⟩
  have hd := hlogd.hasFDerivWithinAt.comp_hasDerivWithinAt u
    ((hasDerivWithinAt_id u (Ico uIn 0)).prodMk
      (Riixi300.vCurve_hasDerivAt (Λ := Λ) hc hup.2).hasDerivWithinAt) hcurve
  have he : EqOn (fun t => Real.log (ξ (t, vCurve c Λ t))) (fun _ => (0 : ℝ)) (Ico uIn 0) := by
    intro t ht
    have hγ : 0 < γ (t, vCurve c Λ t) :=
      div_pos (hSol.2.2.2.2.2.1 _ (hcurve ht)) (hcv _ ht)
    simp only [ξ, div_self hγ.ne', Real.log_one]
  have hzero := (hasDerivWithinAt_const u (Ico uIn 0) (0 : ℝ)).congr he (he hup)
  have heq := (hd.derivWithin (uniqueDiffOn_Ico uIn 0 u hup)).symm.trans
    (hzero.derivWithin (uniqueDiffOn_Ico uIn 0 u hup))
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

end CriticalCollapse.Rii283.Xi
