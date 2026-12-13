module

public import CriticalCollapse.Proofs.Gt36.BondiFields
public import CriticalCollapse.Proofs.Ident.DvLogGamma
public import CriticalCollapse.Proofs.GGGou2.Identities

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set

/-- Graph node P66-TRANS (P66-CLOSE §3.3 Step 3): restrict the actual
background Ray equation and log-gamma identity to an outgoing closed
slice. Both identities are derived from the frozen solution carrier;
they are not additional cone-data hypotheses. -/
theorem coneRayV_of_solution {Λ : ℝ} {I J : Set ℝ} {u : ℝ}
    (hu : u ∈ I) (hJ : UniqueDiffOn ℝ J)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (I ×ˢ J) Ω r φ)
    (hvPos : ∀ p ∈ I ×ˢ J, 0 < partialV (I ×ˢ J) r p) :
    let Q := I ×ˢ J
    let R := fun v => r (u,v)
    let ω := fun v => Real.log (Ω (u,v))
    let f := fun v => φ (u,v)
    let g := fun v => Real.log (Gt36.bondiGamma Q Ω r (u,v))
    ∀ v ∈ J,
      iteratedDerivWithin 2 R J v =
        derivWithin ω J v*derivWithin R J v-R v*(derivWithin f J v)^2 ∧
      derivWithin g J v*derivWithin R J v = R v*(derivWithin f J v)^2 := by
  have hQ := hsol.2.1
  have hΩ := hsol.2.2.1
  have hr := hsol.2.2.2.1
  have hφ := hsol.2.2.2.2.1
  have hω : ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) (I ×ˢ J) :=
    hΩ.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
  have hγ := (Gt36.gt36_forward_regularity hsol hvPos).2.1
  have hg : ContDiffOn ℝ 3 (fun p => Real.log (Gt36.bondiGamma (I ×ˢ J) Ω r p)) (I ×ˢ J) :=
    hγ.log (fun p hp => (div_pos (hsol.2.2.2.2.2.1 p hp) (hvPos p hp)).ne')
  have jet1 {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 1 F (I ×ˢ J))
      (v : ℝ) (hv : v ∈ J) :
      derivWithin (fun v => F (u,v)) J v = partialV (I ×ˢ J) F (u,v) := by
    simpa only [Function.iterate_one, iteratedDerivWithin_one] using
      (GGGou2.iterate_partialV_edge hJ hQ hu 1 hF v hv).symm
  dsimp only
  intro v hv
  have hp : (u,v) ∈ I ×ˢ J := ⟨hu,hv⟩
  rw [jet1 (hω.of_le (by norm_num)) v hv, jet1 (hr.of_le (by norm_num)) v hv,
    jet1 (hφ.of_le (by norm_num)) v hv, jet1 (hg.of_le (by norm_num)) v hv,
    ← GGGou2.iterate_partialV_edge hJ hQ hu 2 (hr.of_le (by norm_num)) v hv]
  have hEq := hsol.2.2.2.2.2.2 (u,v) hp
  have hc := (BPIds2.gt04_constraints_of_ray hQ (hr.of_le (by norm_num))
    (hΩ.of_le (by norm_num)) hp (hsol.2.2.2.2.2.1 _ hp) hEq.2.2.2.1 hEq.2.2.2.2).2
  have hlog := Ident.pDvLogGamma_fst hsol hp (hvPos _ hp).ne'
  change partialV (I ×ˢ J) (fun p => Real.log (Gt36.bondiGamma (I ×ˢ J) Ω r p)) (u,v) = _ at hlog
  refine ⟨?_,?_⟩
  · unfold GT03.constraintV at hc
    simpa only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] using
      (show partialV (I ×ˢ J) (partialV (I ×ˢ J) r) (u,v) =
        partialV (I ×ˢ J) (fun p => Real.log (Ω p)) (u,v)*partialV (I ×ˢ J) r (u,v)-
          r (u,v)*(partialV (I ×ˢ J) φ (u,v))^2 by linarith [hc])
  · rw [hlog]
    exact div_mul_cancel₀ _ (hvPos _ hp).ne'

end CriticalCollapse.P66ExtB
