module

public import CriticalCollapse.Proofs.Gc217.SecondCore
public import CriticalCollapse.Proofs.Ctx202.ConeDenominator
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section

/-!
# CTX-GC(a): the `β`-Holder bound of `Ψ″`

Source: L.680-688 (statement), L.694-695 (Ψ is the LOC4-GAUGE map
normalised at `u₁`), L.664-670 (step 0). Carriers are the `CtxGs187.coneGauge` (`Ψ`),
`CtxGs187.cnField` (centre-normalised fields), `Ctx202.cnConeLength` (barred cone length) and
`ZClass.holderSemi1` (`[·]_β` on an interval). All derivatives are within the closed cone
intervals `[u₁,u₁+ℓ]` and `[u₁,Ψ(u₁+ℓ)]`.
-/

namespace CriticalCollapse.Gc217

open Set ZClass CtxGs187 Ctx202 CtxSmall3 CentreExt CextO2 BdBondi Loc4 Loc4b DoubleNull
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- CTX-GC(a), calculus step: along the outgoing cone
`v ↦ (u₁,v)`, the within-interval derivative of a field differentiable within `D` is its
`∂_v` within `D`. -/
theorem hasDerivWithinAt_cone_line {D : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ} {I : Set ℝ} {u₁ v : ℝ}
    (hg : DifferentiableWithinAt ℝ g D (u₁,v)) (hmap : MapsTo (fun w : ℝ => (u₁,w)) I D) :
    HasDerivWithinAt (fun w => g (u₁,w)) (partialV D g (u₁,v)) I v := by
  have hline : HasDerivWithinAt (fun w : ℝ => (u₁,w)) ((0:ℝ),(1:ℝ)) I v :=
    (hasDerivWithinAt_const v I u₁).prodMk (hasDerivWithinAt_id v I)
  exact hg.hasFDerivWithinAt.comp_hasDerivWithinAt v hline hmap

/-- CTX-GC(a), model cone jets: on the model vertex cone the
first two within-interval derivatives of `r(u₁,·)` are the `∂_v r` and `∂_v²r`. -/
theorem coneModel_jets {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {u₁ ℓ : ℝ}
    (hs : IsDoubleNullSolution k Λ D Ω r φ) (hk : 2 ≤ k) (hℓ : 0 < ℓ)
    (hmap : MapsTo (fun w : ℝ => (u₁,w)) (Icc u₁ (u₁+ℓ)) D) :
    ∀ v ∈ Icc u₁ (u₁+ℓ),
      iteratedDerivWithin 1 (fun w => r (u₁,w)) (Icc u₁ (u₁+ℓ)) v = partialV D r (u₁,v) ∧
      iteratedDerivWithin 2 (fun w => r (u₁,w)) (Icc u₁ (u₁+ℓ)) v =
        partialV D (partialV D r) (u₁,v) := by
  have hcb : u₁ < u₁+ℓ := by linarith
  have hr3 : ContDiffOn ℝ (2+1 : ℕ) r D := hs.2.2.2.1.of_le (by exact_mod_cast (by omega : 2+1 ≤ k+1))
  have hpr : ContDiffOn ℝ 2 (partialV D r) D := Calc.contDiffOn_partialV hs.2.1 hr3
  have h1 : ∀ w ∈ Icc u₁ (u₁+ℓ), HasDerivWithinAt (fun w => r (u₁,w)) (partialV D r (u₁,w))
      (Icc u₁ (u₁+ℓ)) w := fun w hw =>
    hasDerivWithinAt_cone_line (hr3.differentiableOn (by norm_num) _ (hmap hw)) hmap
  have h2 : ∀ w ∈ Icc u₁ (u₁+ℓ), HasDerivWithinAt (fun w => partialV D r (u₁,w))
      (partialV D (partialV D r) (u₁,w)) (Icc u₁ (u₁+ℓ)) w := fun w hw =>
    hasDerivWithinAt_cone_line (hpr.differentiableOn (by norm_num) _ (hmap hw)) hmap
  have he1 : EqOn (iteratedDerivWithin 1 (fun w => r (u₁,w)) (Icc u₁ (u₁+ℓ)))
      (fun w => partialV D r (u₁,w)) (Icc u₁ (u₁+ℓ)) := by
    intro w hw
    rw [iteratedDerivWithin_one]
    exact (h1 w hw).derivWithin (uniqueDiffOn_Icc hcb w hw)
  intro v hv
  refine ⟨he1 hv, ?_⟩
  rw [iteratedDerivWithin_succ, derivWithin_congr he1 (he1 hv)]
  exact (h2 v hv).derivWithin (uniqueDiffOn_Icc hcb v hv)

/-- CTX-GC(a), cone structure: `Ψ` is `C³`
on `[u₁,u₁+ℓ]` and maps it into the barred cone interval `[u₁,Ψ(u₁+ℓ)]`, the barred cone
radius `r̄(u₁,·)` is `C³` there, and the first differentiated cone identity
`∂_v̄ r̄(u₁,Ψ v)·Ψ′(v) = ∂_v r(u₁,v)` holds (from `r̄(u₁,Ψ v) = r(u₁,v)`). -/
theorem coneGauge_first_identity {Λ R a u₁ ℓ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D) :
    ContDiffOn ℝ 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) ∧
    MapsTo (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) (Icc u₁ (u₁+cnConeLength r u₁ ℓ)) ∧
    ContDiffOn ℝ 3 (fun vb => cnField r u₁ ℓ r (u₁,vb)) (Icc u₁ (u₁+cnConeLength r u₁ ℓ)) ∧
    ∀ v ∈ Icc u₁ (u₁+ℓ),
      iteratedDerivWithin 1 (fun vb => cnField r u₁ ℓ r (u₁,vb))
          (Icc u₁ (u₁+cnConeLength r u₁ ℓ)) (coneGauge r u₁ ℓ v) *
        iteratedDerivWithin 1 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) v =
      iteratedDerivWithin 1 (fun w => r (u₁,w)) (Icc u₁ (u₁+ℓ)) v := by
  let Ψ := coneGauge r u₁ ℓ
  let I := Icc u₁ (u₁+ℓ)
  let J := Icc u₁ (u₁+cnConeLength r u₁ ℓ)
  have hcb : u₁ < u₁+ℓ := by linarith
  have hQ : UniqueDiffOn ℝ (centreTriangle u₁ (u₁+ℓ)) := uniqueDiffOn_centreTriangle hcb
  have hQD : centreTriangle u₁ (u₁+ℓ) ⊆ D := fun p hp => (hsub hp).2.2.2
  have hs := hdev.2.2.2.2.2.1
  have hsQ := Model2.isDoubleNullSolution_mono hs hQD hQ
  have hcQ := C3Gauge.loc4Gauge_regularCentre_restrict hs
    (regularCentre_of_development hdev) hQD hQ
  obtain ⟨hΨ,hfix,_,_⟩ := C3Gauge.loc4Gauge_diffeomorphism hcb hsQ hcQ
  change IsIncrDiffeoOn 3 Ψ (Function.invFunOn Ψ I) I (Ψ '' I) at hΨ
  change Ψ u₁ = u₁ at hfix
  obtain ⟨hlen,_,_,hclass⟩ := ctxGc_normalizedClass hΛ hdev hℓ hsub
  have hj : u₁ < u₁+cnConeLength r u₁ ℓ := by linarith
  have hmap : MapsTo Ψ I J := by
    intro v hv
    have h0 : u₁ ∈ I := ⟨le_rfl,hcb.le⟩
    have h1 : u₁+ℓ ∈ I := ⟨hcb.le,le_rfl⟩
    have hLo := hΨ.strictMonoOn.monotoneOn h0 hv hv.1
    have hHi := hΨ.strictMonoOn.monotoneOn hv h1 hv.2
    rw [hfix] at hLo
    refine ⟨hLo,?_⟩
    have he : u₁+cnConeLength r u₁ ℓ = Ψ (u₁+ℓ) := by
      dsimp [Ψ,cnConeLength]
      ring
    change Ψ v ≤ u₁+cnConeLength r u₁ ℓ
    rw [he]
    exact hHi
  have hgc : ContDiffOn ℝ 3 (fun vb => cnField r u₁ ℓ r (u₁,vb)) J := by
    have hh := outgoingTrace_contDiffOn_general hclass.1 le_rfl hj
    have he : (fun vb => cnField r u₁ ℓ r (u₁,vb)) =
        fun v => outgoingTrace (cnTriple Ω r φ u₁ ℓ).1 u₁ v := by
      funext v
      have hc : rhoTInv (outgoingTracePoint u₁ v) = (u₁,v) := by
        ext <;> dsimp [rhoTInv,outgoingTracePoint] <;> ring
      simp only [cnTriple,outgoingTrace,pullbackRhoT,Function.comp_apply,hc]
    rw [he]
    exact hh
  have hEq : EqOn ((fun vb => cnField r u₁ ℓ r (u₁,vb)) ∘ Ψ) (fun w => r (u₁,w)) I := by
    have h0 : u₁ ∈ I := ⟨le_rfl,hcb.le⟩
    have hinv0 : Function.invFunOn Ψ I u₁ = u₁ := by
      have hh := hΨ.leftInvOn h0
      rwa [hfix] at hh
    intro v hv
    change r (Function.invFunOn Ψ I u₁,Function.invFunOn Ψ I (Ψ v)) = r (u₁,v)
    rw [hinv0,hΨ.leftInvOn hv]
  refine ⟨hΨ.contDiffOn, hmap, hgc, ?_⟩
  intro v hv
  have h1 := cone_comp_one hgc hΨ.contDiffOn hmap hv
  rw [iteratedDerivWithin_congr (n := 1) hEq hv] at h1
  exact h1.symm

end CriticalCollapse.Gc217
