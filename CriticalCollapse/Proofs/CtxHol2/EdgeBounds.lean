module

public import CriticalCollapse.Proofs.CtxHol.Finiteness
public import CriticalCollapse.Proofs.CtxHol.System

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set ZClass
open scoped ENNReal

/-- Graph node CTX-HOL: pure tangential edge
suprema are finite at exactly the available classical order. The edge derivatives
are actual iterated within-edge derivatives, identified with the frozen partials. -/
theorem ctxHol_edge_sups_finite {u₀ u₁ v₀ v₁ : ℝ} (hu : u₀ < u₁) (hv : v₀ < v₁)
    (j : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ j f (Icc u₀ u₁ ×ˢ Icc v₀ v₁)) :
    supNorm1 (Icc u₀ u₁) (iteratedDerivWithin j (fun u => f (u,v₀)) (Icc u₀ u₁)) < ⊤ ∧
      supNorm1 (Icc v₀ v₁) (iteratedDerivWithin j (fun v => f (u₀,v)) (Icc v₀ v₁)) < ⊤ := by
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_convex ((convex_Icc _ _).prod (convex_Icc _ _)) (by
    rw [interior_prod_eq,interior_Icc,interior_Icc]
    exact (nonempty_Ioo.mpr hu).prod (nonempty_Ioo.mpr hv))
  have hI : UniqueDiffOn ℝ (Icc u₀ u₁) := uniqueDiffOn_convex (convex_Icc _ _) (by
    rw [interior_Icc]; exact nonempty_Ioo.mpr hu)
  have hJ : UniqueDiffOn ℝ (Icc v₀ v₁) := uniqueDiffOn_convex (convex_Icc _ _) (by
    rw [interior_Icc]; exact nonempty_Ioo.mpr hv)
  have heU := GGGou2.iterate_partialU_edge hI hQ (show v₀ ∈ Icc v₀ v₁ from ⟨le_rfl,hv.le⟩) j hf
  have heV := GGGou2.iterate_partialV_edge hJ hQ (show u₀ ∈ Icc u₀ u₁ from ⟨le_rfl,hu.le⟩) j hf
  have hcU : ContinuousOn (iteratedDerivWithin j (fun u => f (u,v₀)) (Icc u₀ u₁)) (Icc u₀ u₁) :=
    ((GGGou2.contDiffOn_iterate_partialU hQ j 0 (by simpa [Q] using hf)).continuousOn.comp
      (Continuous.continuousOn (by fun_prop)) (fun u hu' => ⟨hu',⟨le_rfl,hv.le⟩⟩)).congr
      (fun u hu' => (heU u hu').symm)
  have hcV : ContinuousOn (iteratedDerivWithin j (fun v => f (u₀,v)) (Icc v₀ v₁)) (Icc v₀ v₁) :=
    ((Calc.contDiffOn_iterate_partialV hQ j 0 (by simpa [Q] using hf)).continuousOn.comp
      (Continuous.continuousOn (by fun_prop)) (fun v hv' => ⟨⟨le_rfl,hu.le⟩,hv'⟩)).congr
      (fun v hv' => (heV v hv').symm)
  obtain ⟨BU,hBU⟩ := isCompact_Icc.exists_bound_of_continuousOn hcU
  obtain ⟨BV,hBV⟩ := isCompact_Icc.exists_bound_of_continuousOn hcV
  constructor
  · apply lt_of_le_of_lt (b := ENNReal.ofReal BU) _ ENNReal.ofReal_lt_top
    apply iSup₂_le
    intro u hu'
    exact ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs] using hBU u hu')
  · apply lt_of_le_of_lt (b := ENNReal.ofReal BV) _ ENNReal.ofReal_lt_top
    apply iSup₂_le
    intro v hv'
    exact ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs] using hBV v hv')

/-- Graph node CTX-HOL: the source edge size
`S_2` is finite for a classical source solution, with no additional edge-sup premise. -/
theorem ctxHol_edgeTwoSup_finite {Λ u₀ u₁ v₀ v₁ : ℝ} (hu : u₀ < u₁) (hv : v₀ < v₁)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) Ω2 r φ) :
    edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ < ⊤ := by
  have hφ := ctxHol_edge_sups_finite hu hv 2 hsol.2.2.2.2.1
  have hω := ctxHol_edge_sups_finite hu hv 2
    (hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne'))
  have hr := ctxHol_edge_sups_finite hu hv 3 hsol.2.2.2.1
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr hφ,hω.1⟩,hω.2⟩,hr.1⟩,hr.2⟩

/-- Graph node CTX-HOL: the two scalar edge suprema
are individual summands of the source size `S_2`. -/
theorem ctxHol_scalar_edge_sups_le (u₀ u₁ v₀ v₁ : ℝ) (Ω2 r φ : ℝ × ℝ → ℝ) :
    supNorm1 (Icc u₀ u₁) (iteratedDerivWithin 2 (fun u => φ (u,v₀)) (Icc u₀ u₁)) ≤
      edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ ∧
    supNorm1 (Icc v₀ v₁) (iteratedDerivWithin 2 (fun v => φ (u₀,v)) (Icc v₀ v₁)) ≤
      edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ := by
  unfold edgeTwoSup
  dsimp only
  constructor
  · exact le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
  · exact le_add_self.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))

end CriticalCollapse.CtxHol
