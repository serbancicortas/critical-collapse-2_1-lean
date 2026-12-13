module

public import CriticalCollapse.Proofs.BnChainE.SolutionExtension

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Bnc181

/-- Graph node BND-THMp, outgoing slope on the extended reference
. The old solution's positive
outgoing slope on its top edge has a positive minimum. Agreement
of the old and extended radius transfers the tangential derivative
bound. Landed BND-POSp then supplies the full positive slope and
radius bounds on the extension. Positivity of the extension's
outgoing derivative is therefore a consequence, not a new input. -/
theorem bndThmp_extended_slope
    {Λ a c H σ : ℝ} {datum : ℝ → ℝ}
    {Ω r φ Ωe re φe : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hac : a < c) (hcH : c < H) (hσ : 0 < σ)
    (hB : IsDoubleNullSolution 3 Λ (bnc04Domain a c H) Ω r φ)
    (hBe : IsDoubleNullSolution 3 Λ (bnc04Domain (a-σ) c H) Ωe re φe)
    (hce : ∀ t, (t,t) ∈ bnc04Domain (a-σ) c H →
      re (t,t)=0 ∧ partialV (bnc04Domain (a-σ) c H) re (t,t)=1/2 ∧
        Ωe (t,t)=1 ∧ φe (t,t)=datum t)
    (heq : EqOn re r (bnc04Domain a c H))
    (hξ : ∀ p ∈ bnc04Domain a c H, 0 < partialV (bnc04Domain a c H) r p) :
    ∃ c₀ > 0, ∀ p ∈ bnc04Domain (a-σ) c H,
      c₀*(p.2-p.1) ≤ re p ∧ c₀ ≤ partialV (bnc04Domain (a-σ) c H) re p := by
  have hm : MapsTo (fun ξ : ℝ => (c,ξ)) (Icc c H) (bnc04Domain a c H) :=
    fun ξ hξ => ⟨hac.le,le_rfl,hξ.1,hξ.2⟩
  have hr : ContDiffOn ℝ 4 (fun ξ => r (c,ξ)) (Icc c H) :=
    hB.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hm
  have hd : ContinuousOn (derivWithin (fun ξ => r (c,ξ)) (Icc c H)) (Icc c H) :=
    hr.continuousOn_derivWithin (uniqueDiffOn_Icc hcH) (by norm_num)
  obtain ⟨ξ,hξmem,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hcH.le) hd
  let c₁ := derivWithin (fun ξ => r (c,ξ)) (Icc c H) ξ
  have hc₁ : 0 < c₁ := by
    dsimp [c₁]
    rw [bndExt_top_derivative hac hcH hB hξmem]
    exact hξ _ (hm hξmem)
  have ht : EqOn (fun ξ => re (c,ξ)) (fun ξ => r (c,ξ)) (Icc c H) :=
    fun ξ hξ => heq (hm hξ)
  have hbound := Tr215.bndPosp hΛ (by linarith : a-σ < c) hcH hc₁ hBe
    (fun p hp he => by
      rcases p with ⟨u,v⟩
      change u=v at he
      subst v
      exact hce u hp)
    (fun ξ hξ => by
      rw [derivWithin_congr ht (ht hξ)]
      exact hmin hξ)
  exact ⟨min (1/2:ℝ) c₁,lt_min (by norm_num) hc₁,hbound⟩

end CriticalCollapse.BnChainE
