module

public import CriticalCollapse.Proofs.Gc217.ConeSecond

@[expose] public section

/-!
# CTX-GC(a), second clause: `[Ψ″]_β ≤ C(K)(1 + [∂_v²r(u₁,·)]_β + [∂_v̄²r̄(u₁,·)]_β)`

Source: L.680-688; step 0, L.664-670; `β = α − 1/2`.
-/

namespace CriticalCollapse.Gc217

open Set ZClass CtxGs187 Ctx202 CtxSmall3 CentreExt CextO2 BdBondi Loc4 Loc4b DoubleNull
open scoped ENNReal

/-- CTX-GC, clause (a), second bullet: in the §2.7
model-gauge setting (development, `Λ < 0`, (K) on the region `Δ(0,a)`), for every centre
triangle `Δ(u₁,u₁+ℓ)`, `0 < ℓ ≤ 1`, in the region, the gauge `Ψ` to the local
centre-normalised coordinates satisfies
`[Ψ″]_β ≤ C(K)(1 + [∂_v²r(u₁,·)]_β + [∂_v̄²r̄(u₁,·)]_β)`, `β = α − 1/2`,
where `Ψ″` and `∂_v²r(u₁,·)` are within `[u₁,u₁+ℓ]` and `∂_v̄²r̄(u₁,·)` is within the barred
cone interval `[u₁,Ψ(u₁+ℓ)]`. The constant depends only on `(K,a,|Λ|)` and is fixed
before `Λ`, the fields and the triangle (the source permits dependence on `(K,K₁,M,a,α,|Λ|)`). Extended
seminorms: no finiteness premise. -/
theorem ctxGc_psiSecond_holder (K a L α : ℝ) (hK : 0 < K) (hα : 1/2 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Λ R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ) (u₁ ℓ : ℝ),
      Λ < 0 → |Λ| = L → IsDevelopment 2 Λ R d D Ω r φ →
      LowerBounds K (lowerRegion a D) D Ω r φ →
      0 < ℓ → ℓ ≤ 1 → centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D →
      holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
          (iteratedDerivWithin 2 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) ≤
        ENNReal.ofReal C * (1 +
          holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
            (iteratedDerivWithin 2 (fun v => r (u₁,v)) (Icc u₁ (u₁+ℓ))) +
          holderSemi1 (α-1/2) (Icc u₁ (u₁+cnConeLength r u₁ ℓ))
            (iteratedDerivWithin 2 (fun vb => cnField r u₁ ℓ r (u₁,vb))
              (Icc u₁ (u₁+cnConeLength r u₁ ℓ)))) := by
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = |geometryBound K a L| := ⟨_, rfl⟩
  have hG : 0 ≤ G := by rw [hGdef]; exact abs_nonneg _
  obtain ⟨cl, hcl_def⟩ : ∃ cl : ℝ,
      cl = K^2*(G + K^2*G)/4*(8*K*G) + 2*G*((K/2)*(G + K^2/2*(2*G))) := ⟨_, rfl⟩
  obtain ⟨cB, hcB_def⟩ : ∃ cB : ℝ, cB = 4*K^2*(1+2*K) := ⟨_, rfl⟩
  have hcl : 0 ≤ cl := by rw [hcl_def]; positivity
  have hcB : 0 ≤ cB := by rw [hcB_def]; positivity
  have hC : 0 < 2*K^2*(1+cl+cB) := by positivity
  refine ⟨2*K^2*(1+cl+cB), hC, ?_⟩
  intro Λ R d D Ω r φ u₁ ℓ hΛ hL hdev hb hℓ hℓ1 hsub
  have hβ0 : 0 ≤ α-1/2 := by linarith
  have hβ1 : α-1/2 ≤ 1 := by linarith
  have hcb : u₁ < u₁+ℓ := by linarith
  obtain ⟨-, -, hd1, hd2⟩ := ctxPersStep0_localGauge_jets hdev hb hcb hsub
  obtain ⟨hΨc, hmapJ, hgc, hfirst⟩ := coneGauge_first_identity hΛ hdev hℓ hsub
  have hid := ctxGc_cone_jet_identities hΛ hdev hℓ hsub
  have hs := hdev.2.2.2.2.2.1
  have hline : MapsTo (fun w : ℝ => (u₁,w)) (Icc u₁ (u₁+ℓ)) D :=
    fun w hw => (hsub ⟨le_rfl,hw.1,hw.2⟩).2.2.2
  have hjm := coneModel_jets hs le_rfl hℓ hline
  have hg0 : ContDiffOn ℝ 3 (fun w => r (u₁,w)) (Icc u₁ (u₁+ℓ)) :=
    hs.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hline
  have hiter2 (f : ℝ → ℝ) (s : Set ℝ) (x : ℝ) :
      iteratedDerivWithin 2 f s x = derivWithin (derivWithin f s) s x := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  -- step-0 facts, in jet notation
  have P1 : ∀ v ∈ Icc u₁ (u₁+ℓ), 2/K ≤ iteratedDerivWithin 1 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) v ∧
      iteratedDerivWithin 1 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) v ≤ 2*K := by
    intro v hv
    rw [iteratedDerivWithin_one]
    exact (hd1 v hv).2
  have P2 : ∀ v ∈ Icc u₁ (u₁+ℓ),
      |iteratedDerivWithin 2 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) v| ≤ 2*G := by
    intro v hv
    rw [hiter2, hGdef, ← hL]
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
    have hGG : geometryBound K a |Λ| ≤ G := by rw [hGdef, hL]; exact le_abs_self _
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
  -- derivative relations
  have D1 : ∀ t ∈ Icc u₁ (u₁+ℓ), HasDerivWithinAt (coneGauge r u₁ ℓ)
      (iteratedDerivWithin 1 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) t) (Icc u₁ (u₁+ℓ)) t := by
    intro t ht
    have hh := jet_hasDeriv hcb hΨc (j := 0) (by norm_num) ht
    simpa only [iteratedDerivWithin_zero] using hh
  have D2 : ∀ t ∈ Icc u₁ (u₁+ℓ), HasDerivWithinAt
      (iteratedDerivWithin 1 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)))
      (iteratedDerivWithin 2 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) t) (Icc u₁ (u₁+ℓ)) t :=
    fun t ht => jet_hasDeriv hcb hΨc (j := 1) (by norm_num) ht
  have D3 : ∀ t ∈ Icc u₁ (u₁+ℓ), HasDerivWithinAt
      (iteratedDerivWithin 1 (fun w => r (u₁,w)) (Icc u₁ (u₁+ℓ)))
      (iteratedDerivWithin 2 (fun w => r (u₁,w)) (Icc u₁ (u₁+ℓ)) t) (Icc u₁ (u₁+ℓ)) t :=
    fun t ht => jet_hasDeriv hcb hg0 (j := 1) (by norm_num) ht
  have hCne : ENNReal.ofReal (2*K^2*(1+cl+cB)) ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  by_cases hAinf : holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
      (iteratedDerivWithin 2 (fun v => r (u₁,v)) (Icc u₁ (u₁+ℓ))) = ⊤
  · rw [hAinf]; simp [ENNReal.mul_top hCne]
  by_cases hBinf : holderSemi1 (α-1/2) (Icc u₁ (u₁+cnConeLength r u₁ ℓ))
      (iteratedDerivWithin 2 (fun vb => cnField r u₁ ℓ r (u₁,vb))
        (Icc u₁ (u₁+cnConeLength r u₁ ℓ))) = ⊤
  · rw [hBinf]; simp [ENNReal.mul_top hCne]
  set hA := (holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
      (iteratedDerivWithin 2 (fun v => r (u₁,v)) (Icc u₁ (u₁+ℓ)))).toReal with hAdef
  set hB := (holderSemi1 (α-1/2) (Icc u₁ (u₁+cnConeLength r u₁ ℓ))
      (iteratedDerivWithin 2 (fun vb => cnField r u₁ ℓ r (u₁,vb))
        (Icc u₁ (u₁+cnConeLength r u₁ ℓ)))).toReal with hBdef
  have hA0 : 0 ≤ hA := ENNReal.toReal_nonneg
  have hB0 : 0 ≤ hB := ENNReal.toReal_nonneg
  have hpair : ∀ x ∈ Icc u₁ (u₁+ℓ), ∀ y ∈ Icc u₁ (u₁+ℓ), x ≠ y →
      |iteratedDerivWithin 2 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) x -
        iteratedDerivWithin 2 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) y| ≤
      2*K^2*(1+cl+cB)*(1+hA+hB) * |x-y|^(α-1/2) := by
    intro x hx y hy _hxy
    have hd1' : |x-y| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have hdt : |x-y| ≤ |x-y|^(α-1/2) := abs_le_rpow_of_abs_le_one hβ1 hd1'
    have hΔp1 := lipschitz_of_deriv_bound D2 P2 hx hy
    have hΔa1 := lipschitz_of_deriv_bound D3 P4 hx hy
    have hΔa2 := pair_of_holderSemi1 hAinf hx hy
    have hΨlip : |coneGauge r u₁ ℓ x - coneGauge r u₁ ℓ y| ≤ 2*K*|x-y| :=
      lipschitz_of_deriv_bound D1 (fun t ht => by
        rw [abs_of_pos ((by positivity : (0:ℝ) < 2/K).trans_le (P1 t ht).1)]
        exact (P1 t ht).2) hx hy
    have hΔb0 := pair_of_holderSemi1 hBinf (hmapJ hx) (hmapJ hy)
    have hpow : |coneGauge r u₁ ℓ x - coneGauge r u₁ ℓ y|^(α-1/2) ≤
        (1+2*K)*|x-y|^(α-1/2) := by
      calc |coneGauge r u₁ ℓ x - coneGauge r u₁ ℓ y|^(α-1/2)
          ≤ (2*K*|x-y|)^(α-1/2) := Real.rpow_le_rpow (abs_nonneg _) hΨlip hβ0
        _ = (2*K)^(α-1/2)*|x-y|^(α-1/2) := Real.mul_rpow (by positivity) (abs_nonneg _)
        _ ≤ (1+2*K)*|x-y|^(α-1/2) := by
          gcongr
          exact rpow_le_one_add (by positivity) hβ0 hβ1
    have hΔb : |iteratedDerivWithin 2 (fun vb => cnField r u₁ ℓ r (u₁,vb))
          (Icc u₁ (u₁+cnConeLength r u₁ ℓ)) (coneGauge r u₁ ℓ x) -
        iteratedDerivWithin 2 (fun vb => cnField r u₁ ℓ r (u₁,vb))
          (Icc u₁ (u₁+cnConeLength r u₁ ℓ)) (coneGauge r u₁ ℓ y)| ≤
        hB*(1+2*K)*|x-y|^(α-1/2) := by
      calc _ ≤ hB * |coneGauge r u₁ ℓ x - coneGauge r u₁ ℓ y|^(α-1/2) := hΔb0
        _ ≤ hB * ((1+2*K)*|x-y|^(α-1/2)) := mul_le_mul_of_nonneg_left hpow hB0
        _ = hB*(1+2*K)*|x-y|^(α-1/2) := by ring
    exact psiSecond_pair_core hcl_def hcB_def hK hG hA0 hB0 (abs_nonneg _) hdt
      (P1 x hx) (P1 y hy) (P2 x hx) (P2 y hy) (P3 x hx) (P3 y hy) (P4 x hx)
      (hfirst x hx) (hfirst y hy) (P6 x hx) (P6 y hy) hΔp1 hΔa1 hΔa2 hΔb
  refine (holderSemi1_le_of_pair_bound hpair).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add (by positivity) hB0,
    ENNReal.ofReal_add zero_le_one hA0, ENNReal.ofReal_one, hAdef, hBdef,
    ENNReal.ofReal_toReal hAinf, ENNReal.ofReal_toReal hBinf]

end CriticalCollapse.Gc217
