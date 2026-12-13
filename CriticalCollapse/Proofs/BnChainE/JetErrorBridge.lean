module

public import CriticalCollapse.Proofs.BnChainE.BulkSource
public import CriticalCollapse.Proofs.BnChainD.JetReconstruction

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology BnChainD

/-- Graph nodes BND-NC/BND-BULK, scalar components of actual
directional derivatives. A fixed
linear coordinate projection commutes with the within derivative. -/
theorem bndBulk_partial_clm
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set (ℝ × ℝ)} {X : ℝ × ℝ → E}
    (hD : UniqueDiffOn ℝ D) (hX : DifferentiableOn ℝ X D)
    (ℓ : E →L[ℝ] F) {p : ℝ × ℝ} (hp : p ∈ D) (v : ℝ × ℝ) :
    bndPartial D v (fun p => ℓ (X p)) p=ℓ (bndPartial D v X p) := by
  have he := (ℓ.hasFDerivAt.comp_hasFDerivWithinAt p
    (hX p hp).hasFDerivWithinAt).fderivWithin (hD p hp)
  exact congrArg (fun A : (ℝ × ℝ) →L[ℝ] F => A v) he

/-- Graph nodes BND-NC/BND-BULK, coordinate projections of W
. The five vector components are
exactly the corresponding ordered scalar jets, including edges. -/
theorem bndBulk_scalar_jet {D : Set (ℝ × ℝ)}
    {X : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hD : UniqueDiffOn ℝ D) (hX : ContDiffOn ℝ 2 X D)
    (ℓ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) {p : ℝ × ℝ} (hp : p ∈ D) :
    let w := bndJet D X p
    ![ℓ w.1,ℓ w.2.1,ℓ w.2.2.1,ℓ w.2.2.2.1,ℓ w.2.2.2.2] =
      ![bnc05Jet D (fun p => ℓ (X p)) p 0,bnc05Jet D (fun p => ℓ (X p)) p 1,
        bnc05Jet D (fun p => ℓ (X p)) p 2,bnc05Jet D (fun p => ℓ (X p)) p 3,
        bnc05Jet D (fun p => ℓ (X p)) p 6] := by
  have he (v : ℝ × ℝ) : EqOn (bndPartial D v (fun p => ℓ (X p)))
      (fun p => ℓ (bndPartial D v X p)) D :=
    fun p hp => bndBulk_partial_clm hD (hX.differentiableOn two_ne_zero) ℓ hp v
  have hsecond (v : ℝ × ℝ) :
      bndPartial D v (bndPartial D v (fun p => ℓ (X p))) p =
        ℓ (bndPartial D v (bndPartial D v X) p) := by
    change fderivWithin ℝ _ D p v = _
    rw [fderivWithin_congr (he v) (he v hp)]
    exact bndBulk_partial_clm hD
      ((bndBulk_partial_regular v hD hX).differentiableOn one_ne_zero) ℓ hp v
  funext i
  fin_cases i
  · rfl
  · exact (he (1,0) hp).symm
  · exact (he (0,1) hp).symm
  · exact (hsecond (1,0)).symm
  · exact (hsecond (0,1)).symm

/-- Graph nodes BND-NC/BND-BULK, the exact fifteen-component
source error from the three ambient C2 jet vectors
. Each of the fifteen
scalar errors is bounded by B, so their source l1 sum is at most
15B. Both domains may vary and all jets remain within them. -/
theorem bndBulk_error_of_scalar_jets {D Q : Set (ℝ × ℝ)}
    {X Y : ℝ × ℝ → ℝ × ℝ × ℝ} {B : ℝ}
    (hD : UniqueDiffOn ℝ D) (hQ : UniqueDiffOn ℝ Q)
    (hX : ContDiffOn ℝ 2 X D) (hY : ContDiffOn ℝ 2 Y Q)
    {p : ℝ × ℝ} (hp : p ∈ D) (hq : p ∈ Q)
    (h₁ : ‖bnc05Jet D (fun p => (X p).1) p-bnc05Jet Q (fun p => (Y p).1) p‖ ≤ B)
    (h₂ : ‖bnc05Jet D (fun p => (X p).2.1) p-bnc05Jet Q (fun p => (Y p).2.1) p‖ ≤ B)
    (h₃ : ‖bnc05Jet D (fun p => (X p).2.2) p-bnc05Jet Q (fun p => (Y p).2.2) p‖ ≤ B) :
    bndJetError (bndJet D X p) (bndJet Q Y p) ≤ 15*B := by
  let w := bndJet D X p
  let z := bndJet Q Y p
  let W : Fin 5 → ℝ × ℝ × ℝ := ![w.1,w.2.1,w.2.2.1,w.2.2.2.1,w.2.2.2.2]
  let Z : Fin 5 → ℝ × ℝ × ℝ := ![z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2]
  have hproj (ℓ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ)
      (hb : ‖bnc05Jet D (fun p => ℓ (X p)) p-bnc05Jet Q (fun p => ℓ (Y p)) p‖ ≤ B)
      (i : Fin 5) : |ℓ (W i-Z i)| ≤ B := by
    have heX := congrFun (bndBulk_scalar_jet hD hX ℓ hp) i
    have heY := congrFun (bndBulk_scalar_jet hQ hY ℓ hq) i
    have he (W : Fin 5 → ℝ × ℝ × ℝ) :
        ℓ (W i)=(![ℓ (W 0),ℓ (W 1),ℓ (W 2),ℓ (W 3),ℓ (W 4)] : Fin 5 → ℝ) i := by
      fin_cases i <;> rfl
    rw [map_sub,he W,he Z]
    change |(![ℓ w.1,ℓ w.2.1,ℓ w.2.2.1,ℓ w.2.2.2.1,ℓ w.2.2.2.2] : Fin 5 → ℝ) i-
      (![ℓ z.1,ℓ z.2.1,ℓ z.2.2.1,ℓ z.2.2.2.1,ℓ z.2.2.2.2] : Fin 5 → ℝ) i| ≤ B
    rw [heX,heY]
    have hj (v : Fin 7 → ℝ) :
        (![v 0,v 1,v 2,v 3,v 6] : Fin 5 → ℝ) i=v ((![0,1,2,3,6] : Fin 5 → Fin 7) i) := by
      fin_cases i <;> rfl
    rw [hj,hj]
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using (norm_le_pi_norm
      (bnc05Jet D (fun p => ℓ (X p)) p-bnc05Jet Q (fun p => ℓ (Y p)) p)
      ((![0,1,2,3,6] : Fin 5 → Fin 7) i)).trans hb
  let ℓ₁ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let ℓ₂ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let ℓ₃ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hn (i : Fin 5) : ‖W i-Z i‖ ≤ B := by
    exact max_le (hproj ℓ₁ h₁ i) (max_le (hproj ℓ₂ h₂ i) (hproj ℓ₃ h₃ i))
  have hl (i : Fin 5) : ‖bndL1FieldEquiv (W i-Z i)‖ ≤ 3*B :=
    (bndBulk_l1_field_comparison _).2.trans (mul_le_mul_of_nonneg_left (hn i) (by norm_num))
  have h0 := hl 0
  have h1 := hl 1
  have h2 := hl 2
  have h3 := hl 3
  have h4 := hl 4
  change ‖bndL1FieldEquiv (w.1-z.1)‖+
    ‖bndL1PairEquiv (w.2.1-z.2.1,w.2.2.2.1-z.2.2.2.1)‖+
    ‖bndL1PairEquiv (w.2.2.1-z.2.2.1,w.2.2.2.2-z.2.2.2.2)‖ ≤ _
  rw [bndBulk_l1_pair,bndBulk_l1_pair]
  change ‖bndL1FieldEquiv (w.1-z.1)‖ ≤ 3*B at h0
  change ‖bndL1FieldEquiv (w.2.1-z.2.1)‖ ≤ 3*B at h1
  change ‖bndL1FieldEquiv (w.2.2.1-z.2.2.1)‖ ≤ 3*B at h2
  change ‖bndL1FieldEquiv (w.2.2.2.1-z.2.2.2.1)‖ ≤ 3*B at h3
  change ‖bndL1FieldEquiv (w.2.2.2.2-z.2.2.2.2)‖ ≤ 3*B at h4
  linarith

end CriticalCollapse.BnChainE
