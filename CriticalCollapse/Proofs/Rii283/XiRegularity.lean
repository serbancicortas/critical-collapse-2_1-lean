module

public import CriticalCollapse.Proofs.Rii283.XiExact

@[expose] public section

namespace CriticalCollapse.Rii283.Xi

open Set MeasureTheory Filter Topology DoubleNull Riixi300

/-- Graph node RII-XI (RII-MAIN-GAPS §4 L.124–129, L.153): ξ is C¹ and its
source-defined error I is continuous on the closed bootstrap domain, including a
zero-area domain. This supplies the regularity needed to integrate the exact ODE. -/
lemma riiXi_regularity {c Λ uIn uTilde vTilde : ℝ} (hc : c ≠ 0) (hΛ : Λ < 0)
    (hTilde : (uTilde, vTilde) ∈ regionII c Λ uIn)
    (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ)
    (hSub : regionIIBootXi c Λ uIn uTilde vTilde ⊆ D)
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hu : MapsTo Prod.fst D (Ico uIn 0))
    (hcurve : MapsTo (fun t => (t, vCurve c Λ t)) (Ico uIn 0) D)
    (hcv : ∀ t ∈ Ico uIn 0, 0 < partialV D r (t, vCurve c Λ t))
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
    exact (riiXi_exact_equations hc hΛ hTilde D Ω2 r φ hSub hSol hu hcurve hcv
      hr_pos hdvr_pos p hp).2.2.2.2.2.1
  refine ⟨hξ_cd, ?_⟩
  have hpow : ContinuousOn (fun q : ℝ × ℝ => |q.1| ^ (1 - alphaC c)) E :=
    continuousOn_fst.abs.rpow_const (fun p hp => Or.inl (abs_ne_zero.mpr hp.1.2.1.ne))
  have hdiv : ContinuousOn (fun q : ℝ × ℝ => (c ^ 2 + alphaC c) / |q.1|) E :=
    continuousOn_const.div continuousOn_fst.abs (fun p hp => abs_ne_zero.mpr hp.1.2.1.ne)
  exact (((hξ_cd.continuousOn.sub continuousOn_const).mul hpow).sub hdiv).sub hderivCont

end CriticalCollapse.Rii283.Xi
