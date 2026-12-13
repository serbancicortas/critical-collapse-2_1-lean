module

public import CriticalCollapse.Proofs.Gc217.GcA

@[expose] public section

/-!
# CTX-GC(a)/(c): pointwise bound of `Ψ‴` by real cone bounds

Source: L.686-688 (`Ψ‴ = [H_m‴ − H_c‴(Ψ)Ψ′³ − 3H_c″(Ψ)Ψ′Ψ″]/H_c′(Ψ)`),
step 0 L.664-670. The same computation as inside `Gc217.ctxGc_psiThird_holder`, exported with
real pointwise bounds `sA ≥ |∂_v³r(u₁,·)|`, `sB ≥ |∂_v̄³r̄(u₁,·)|` (needed for GC(c), L.706).
-/

namespace CriticalCollapse.Gc226

open Set ZClass CtxGs187 Ctx202 CtxSmall3 CentreExt CextO2 BdBondi Loc4 Loc4b DoubleNull Gc217
open scoped ENNReal

/-- CTX-GC(a), pointwise third gauge jet: in the §2.7 setting
(development, `Λ < 0`, (K) on the region), on a centre triangle `Δ(u₁,u₁+ℓ)` in the region,
if `|∂_v³r(u₁,·)| ≤ sA` on `[u₁,u₁+ℓ]` and `|∂_v̄³r̄(u₁,·)| ≤ sB` on `[u₁,Ψ(u₁+ℓ)]`, then
`|Ψ‴| ≤ 2K²(sA + 8K³sB + 12KG(K²(G+K²G)/4))` on `[u₁,u₁+ℓ]`, `G = |geometryBound K a |Λ||`. -/
theorem psiThird_pointwise {Λ R a K u₁ ℓ sA sB : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hK : 0 < K) (hΛ : Λ < 0) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D)
    (Pa3 : ∀ v ∈ Icc u₁ (u₁+ℓ),
      |iteratedDerivWithin 3 (fun w => r (u₁,w)) (Icc u₁ (u₁+ℓ)) v| ≤ sA)
    (Pb3 : ∀ w ∈ Icc u₁ (u₁+cnConeLength r u₁ ℓ),
      |iteratedDerivWithin 3 (fun vb => cnField r u₁ ℓ r (u₁,vb))
        (Icc u₁ (u₁+cnConeLength r u₁ ℓ)) w| ≤ sB) :
    ∀ v ∈ Icc u₁ (u₁+ℓ), |iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) v| ≤
      2*K^2*(sA + 8*K^3*sB + 12*K*|geometryBound K a (|Λ|)| *
        (K^2*(|geometryBound K a (|Λ|)| + K^2*|geometryBound K a (|Λ|)|)/4)) := by
  set G := |geometryBound K a (|Λ|)| with hGdef
  have hG : 0 ≤ G := abs_nonneg _
  have hcb : u₁ < u₁+ℓ := by linarith
  obtain ⟨-, -, hd1, hd2⟩ := ctxPersStep0_localGauge_jets hdev hb hcb hsub
  obtain ⟨hΨc, hmapJ, -, hfirst⟩ := coneGauge_first_identity hΛ hdev hℓ hsub
  have hid := ctxGc_cone_jet_identities hΛ hdev hℓ hsub
  have hs := hdev.2.2.2.2.2.1
  have hline : MapsTo (fun w : ℝ => (u₁,w)) (Icc u₁ (u₁+ℓ)) D :=
    fun w hw => (hsub ⟨le_rfl,hw.1,hw.2⟩).2.2.2
  have hjm := coneModel_jets hs le_rfl hℓ hline
  have hiter2 (f : ℝ → ℝ) (s : Set ℝ) (x : ℝ) :
      iteratedDerivWithin 2 f s x = derivWithin (derivWithin f s) s x := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have P1 : ∀ v ∈ Icc u₁ (u₁+ℓ), 2/K ≤ iteratedDerivWithin 1 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) v ∧
      iteratedDerivWithin 1 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) v ≤ 2*K := by
    intro v hv
    rw [iteratedDerivWithin_one]
    exact (hd1 v hv).2
  have P2 : ∀ v ∈ Icc u₁ (u₁+ℓ),
      |iteratedDerivWithin 2 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) v| ≤ 2*G := by
    intro v hv
    rw [hiter2]
    exact (hd2 v hv).2
  have P3 : ∀ v ∈ Icc u₁ (u₁+ℓ), K⁻¹ ≤ iteratedDerivWithin 1 (fun w => r (u₁,w)) (Icc u₁ (u₁+ℓ)) v ∧
      iteratedDerivWithin 1 (fun w => r (u₁,w)) (Icc u₁ (u₁+ℓ)) v ≤ K := by
    intro v hv
    rw [(hjm v hv).1]
    have hp := hsub (show (u₁,v) ∈ centreTriangle u₁ (u₁+ℓ) from ⟨le_rfl,hv.1,hv.2⟩)
    exact ⟨hb.radiusVLower _ hp, hb.radiusVUpper _ hp⟩
  have P4 : ∀ v ∈ Icc u₁ (u₁+ℓ), |iteratedDerivWithin 2 (fun w => r (u₁,w)) (Icc u₁ (u₁+ℓ)) v| ≤ G := by
    intro v hv
    rw [(hjm v hv).2]
    have hp := hsub (show (u₁,v) ∈ centreTriangle u₁ (u₁+ℓ) from ⟨le_rfl,hv.1,hv.2⟩)
    have hh := ctxPersP1_geometry hdev hb hp
    have hGG : geometryBound K a |Λ| ≤ G := le_abs_self _
    linarith [abs_nonneg (partialV D (fun p => Real.log (Ω p)) (u₁,v)),
      abs_nonneg (partialU D (fun p => Real.log (Ω p)) (u₁,v)),
      abs_nonneg (partialU D (partialU D r) (u₁,v)),
      abs_nonneg (partialU D (partialV D r) (u₁,v)),
      abs_nonneg (partialV D (partialU D r) (u₁,v))]
  have hHm : modelConeRadius r u₁ = (2:ℝ) • (fun w => r (u₁,w)) := by
    funext w; simp only [modelConeRadius, Pi.smul_apply, smul_eq_mul]
  have hHc : cnConeRadius r u₁ ℓ = (2:ℝ) • (fun vb => cnField r u₁ ℓ r (u₁,vb)) := by
    funext w; simp only [cnConeRadius, Pi.smul_apply, smul_eq_mul]
  have P6 : ∀ v ∈ Icc u₁ (u₁+ℓ),
      iteratedDerivWithin 1 (fun vb => cnField r u₁ ℓ r (u₁,vb)) (Icc u₁ (u₁+cnConeLength r u₁ ℓ))
          (coneGauge r u₁ ℓ v) * iteratedDerivWithin 2 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) v =
        iteratedDerivWithin 2 (fun w => r (u₁,w)) (Icc u₁ (u₁+ℓ)) v -
          iteratedDerivWithin 2 (fun vb => cnField r u₁ ℓ r (u₁,vb))
            (Icc u₁ (u₁+cnConeLength r u₁ ℓ)) (coneGauge r u₁ ℓ v) *
          iteratedDerivWithin 1 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) v^2 := by
    intro v hv
    have hh := (hid v hv).1
    simp only [hHm, hHc, iteratedDerivWithin_const_smul_field, smul_eq_mul] at hh
    linarith
  have P7 : ∀ v ∈ Icc u₁ (u₁+ℓ),
      iteratedDerivWithin 1 (fun vb => cnField r u₁ ℓ r (u₁,vb)) (Icc u₁ (u₁+cnConeLength r u₁ ℓ))
          (coneGauge r u₁ ℓ v) * iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) v =
        iteratedDerivWithin 3 (fun w => r (u₁,w)) (Icc u₁ (u₁+ℓ)) v -
          iteratedDerivWithin 3 (fun vb => cnField r u₁ ℓ r (u₁,vb))
            (Icc u₁ (u₁+cnConeLength r u₁ ℓ)) (coneGauge r u₁ ℓ v) *
          iteratedDerivWithin 1 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) v^3 -
          3*iteratedDerivWithin 2 (fun vb => cnField r u₁ ℓ r (u₁,vb))
            (Icc u₁ (u₁+cnConeLength r u₁ ℓ)) (coneGauge r u₁ ℓ v) *
          iteratedDerivWithin 1 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) v *
          iteratedDerivWithin 2 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) v := by
    intro v hv
    have hh := (hid v hv).2
    simp only [hHm, hHc, iteratedDerivWithin_const_smul_field, smul_eq_mul] at hh
    linarith
  intro v hv
  exact psiThird_sup_core hK hG (P1 v hv) (P2 v hv) (P3 v hv) (P4 v hv) (Pa3 v hv)
    (Pb3 _ (hmapJ hv)) (hfirst v hv) (P6 v hv) (P7 v hv)

end CriticalCollapse.Gc226
