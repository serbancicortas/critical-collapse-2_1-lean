module

public import CriticalCollapse.Proofs.Ctx202.GaugeCarriers

@[expose] public section
namespace CriticalCollapse.Cext206
open Set CentreExt CextO2 CtxGs187 Ctx202 BdBondi

/-- Graph node CTX-NEAR, uniform width conversion: a model triangle of width ℓ has normalized width
at most 2Kℓ. Thus every normalized analytic threshold is met by a model
width chosen from K alone, uniformly in the vertex and the solution. -/
theorem ctxNear_normalizedWidth_le {Λ R a K c ℓ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle c (c+ℓ) ⊆ lowerRegion a D) :
    cnConeLength r c ℓ ≤ 2*K*ℓ := by
  let f := coneGauge r c ℓ
  let I := Icc c (c+ℓ)
  have hcb : c < c+ℓ := by linarith
  have hj := ctxPersStep0_localGauge_jets hdev hb hcb hsub
  have hK : 0 < K := by
    have hc : (c,c) ∈ lowerRegion a D := hsub ⟨le_rfl,le_rfl,hcb.le⟩
    exact (hdev.2.2.2.2.2.1.2.2.2.2.2.1 _ hc.2.2.2).trans_le (hb.lapseUpper _ hc)
  have hfd : ∀ t ∈ I, HasDerivWithinAt f (derivWithin f I t) I t :=
    fun t ht => (hj.1.differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have hnorm : ∀ t ∈ I, ‖derivWithin f I t‖ ≤ 2*K := by
    intro t ht
    have hlo : 2/K ≤ derivWithin f I t := (hj.2.2.1 t ht).2.1
    have hhi : derivWithin f I t ≤ 2*K := (hj.2.2.1 t ht).2.2
    rw [Real.norm_eq_abs,abs_of_nonneg (le_trans (by positivity : 0 ≤ 2/K) hlo)]
    exact hhi
  have hm := (convex_Icc c (c+ℓ)).norm_image_sub_le_of_norm_hasDerivWithin_le hfd hnorm
    (show c ∈ I from ⟨le_rfl,hcb.le⟩) (show c+ℓ ∈ I from ⟨hcb.le,le_rfl⟩)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,show c+ℓ-c=ℓ by ring,abs_of_pos hℓ] at hm
  have hfc : f c = c := hj.2.1
  rw [hfc] at hm
  exact (le_abs_self _).trans hm

/-- Graph node CTX-NEAR, fixed source threshold conversion
: the model-width inequality is sufficient for
any prescribed normalized analytic threshold. No field-dependent width
choice is introduced. -/
theorem ctxNear_normalizedWidth_small {Λ R a K c ℓ w : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle c (c+ℓ) ⊆ lowerRegion a D)
    (hw : 2*K*ℓ ≤ w) : cnConeLength r c ℓ ≤ w :=
  (ctxNear_normalizedWidth_le hdev hb hℓ hsub).trans hw

end CriticalCollapse.Cext206
