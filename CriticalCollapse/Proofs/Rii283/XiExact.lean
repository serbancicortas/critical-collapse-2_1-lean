module

public import CriticalCollapse.Proofs.Rii283.XiAmbient

@[expose] public section

namespace CriticalCollapse.Rii283.Xi

open Set MeasureTheory Filter Topology DoubleNull Riixi300

/-- Graph node RII-XI (RII-MAIN-GAPS §4 L.111–129): exact equations (4.1)–(4.2)
on the ambient solution carrier, with the degenerate curve corner included. -/
theorem riiXi_exact_equations {c Λ uIn uTilde vTilde : ℝ} (hc : c ≠ 0) (hΛ : Λ < 0)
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
  obtain ⟨hξp, hξd, hlogd, hdvγ⟩ := logXi_differentiable hc hSol hu hcurve hcv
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
    have hcurveEq := (logXi_curve hc hSol hu hcurve hcv (hu (hSub hp))
      (by simpa only [← hp_eq] using hr_pos p hp)).2
    have hξone : ξ p = 1 := by
      dsimp [ξ, γC]
      conv_lhs => arg 1; rw [hp_eq]
      exact div_self hγCp.ne'
    have hrCeq : r p = rC p.1 := congrArg r hp_eq
    rw [hpv, intervalIntegral.integral_same, add_zero, hξone, mul_one, hrCeq, sub_self, mul_zero, add_zero]
    simpa only [← hp_eq] using hcurveEq

end CriticalCollapse.Rii283.Xi
