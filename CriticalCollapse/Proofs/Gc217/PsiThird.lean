module

public import CriticalCollapse.Proofs.Gc217.ThirdPair
public import CriticalCollapse.Proofs.Gc217.PsiSecond

@[expose] public section

/-!
# CTX-GC(a), third clause: `|Ψ‴| + [Ψ‴]_β ≤ C(K)(1 + |∂_v³r| + [∂_v³r]_β + |∂_v̄³r̄| + [∂_v̄³r̄]_β)`

Source: L.680-688 (cone quantities on the vertex cone `u = u₁`);
step 0, L.664-670; `β = α − 1/2`. `|·|` is the sup over the cone interval (`ZClass.supNorm1`).
-/

namespace CriticalCollapse.Gc217

open Set ZClass CtxGs187 Ctx202 CtxSmall3 CentreExt CextO2 BdBondi Loc4 Loc4b DoubleNull
open scoped ENNReal

/-- CTX-GC(a), bookkeeping: a finite sup norm bounds every value. -/
theorem abs_le_of_supNorm1 {S : Set ℝ} {f : ℝ → ℝ} (hfin : supNorm1 S f ≠ ⊤) {x : ℝ} (hx : x ∈ S) :
    |f x| ≤ (supNorm1 S f).toReal := by
  have hle : ENNReal.ofReal |f x| ≤ supNorm1 S f := by
    unfold supNorm1
    exact le_iSup₂_of_le x hx le_rfl
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle

/-- CTX-GC(a), bookkeeping: a pointwise bound bounds the sup norm. -/
theorem supNorm1_le_of_bound {S : Set ℝ} {f : ℝ → ℝ} {B : ℝ} (h : ∀ x ∈ S, |f x| ≤ B) :
    supNorm1 S f ≤ ENNReal.ofReal B :=
  iSup₂_le fun x hx => ENNReal.ofReal_le_ofReal (h x hx)

/-- CTX-GC, clause (a), third bullet: in the §2.7
model-gauge setting (development, `Λ < 0`, (K) on the region `Δ(0,a)`), for every centre
triangle `Δ(u₁,u₁+ℓ)`, `0 < ℓ ≤ 1`, in the region, the gauge `Ψ` to the local
centre-normalised coordinates satisfies
`|Ψ‴| + [Ψ‴]_β ≤ C(K)(1 + |∂_v³r(u₁,·)| + [∂_v³r(u₁,·)]_β + |∂_v̄³r̄(u₁,·)| + [∂_v̄³r̄(u₁,·)]_β)`,
`β = α − 1/2`, sups and seminorms over the model cone interval `[u₁,u₁+ℓ]` (for `Ψ`, `r`) and
the barred cone interval `[u₁,Ψ(u₁+ℓ)]` (for `r̄`), within-interval derivatives.
The constant depends only on `(K,a,|Λ|)`, fixed before `Λ`, the fields and the triangle.
Extended norms: no finiteness premise. -/
theorem ctxGc_psiThird_holder (K a L α : ℝ) (hK : 0 < K) (hα : 1/2 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Λ R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ) (u₁ ℓ : ℝ),
      Λ < 0 → |Λ| = L → IsDevelopment 2 Λ R d D Ω r φ →
      LowerBounds K (lowerRegion a D) D Ω r φ →
      0 < ℓ → ℓ ≤ 1 → centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D →
      supNorm1 (Icc u₁ (u₁+ℓ)) (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) +
        holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
          (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) ≤
        ENNReal.ofReal C * (1 +
          supNorm1 (Icc u₁ (u₁+ℓ))
            (iteratedDerivWithin 3 (fun v => r (u₁,v)) (Icc u₁ (u₁+ℓ))) +
          holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
            (iteratedDerivWithin 3 (fun v => r (u₁,v)) (Icc u₁ (u₁+ℓ))) +
          supNorm1 (Icc u₁ (u₁+cnConeLength r u₁ ℓ))
            (iteratedDerivWithin 3 (fun vb => cnField r u₁ ℓ r (u₁,vb))
              (Icc u₁ (u₁+cnConeLength r u₁ ℓ))) +
          holderSemi1 (α-1/2) (Icc u₁ (u₁+cnConeLength r u₁ ℓ))
            (iteratedDerivWithin 3 (fun vb => cnField r u₁ ℓ r (u₁,vb))
              (Icc u₁ (u₁+cnConeLength r u₁ ℓ)))) := by
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = |geometryBound K a L| := ⟨_, rfl⟩
  have hG : 0 ≤ G := by rw [hGdef]; exact abs_nonneg _
  obtain ⟨M, hM, hcore⟩ := psiThird_pair_core K G hK hG
  obtain ⟨MS, hMS⟩ : ∃ MS : ℝ, MS = 2*K^2*(1 + 8*K^3 + 12*K*G*(K^2*(G + K^2*G)/4)) := ⟨_, rfl⟩
  have hMS0 : 0 ≤ MS := by rw [hMS]; positivity
  have hC : 0 < MS + M := by linarith
  refine ⟨MS + M, hC, ?_⟩
  intro Λ R d D Ω r φ u₁ ℓ hΛ hL hdev hb hℓ hℓ1 hsub
  have hβ0 : 0 ≤ α-1/2 := by linarith
  have hβ1 : α-1/2 ≤ 1 := by linarith
  have hcb : u₁ < u₁+ℓ := by linarith
  obtain ⟨-, -, hd1, hd2⟩ := ctxPersStep0_localGauge_jets hdev hb hcb hsub
  obtain ⟨hΨc, hmapJ, hgc, hfirst⟩ := coneGauge_first_identity hΛ hdev hℓ hsub
  have hjlen : u₁ < u₁+cnConeLength r u₁ ℓ := by
    linarith [(ctxGc_normalizedClass hΛ hdev hℓ hsub).1]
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
  have D4 : ∀ t ∈ Icc u₁ (u₁+ℓ), HasDerivWithinAt
      (iteratedDerivWithin 2 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)))
      (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) t) (Icc u₁ (u₁+ℓ)) t :=
    fun t ht => jet_hasDeriv hcb hΨc (j := 2) (by norm_num) ht
  have D5 : ∀ t ∈ Icc u₁ (u₁+cnConeLength r u₁ ℓ), HasDerivWithinAt
      (iteratedDerivWithin 2 (fun vb => cnField r u₁ ℓ r (u₁,vb)) (Icc u₁ (u₁+cnConeLength r u₁ ℓ)))
      (iteratedDerivWithin 3 (fun vb => cnField r u₁ ℓ r (u₁,vb))
        (Icc u₁ (u₁+cnConeLength r u₁ ℓ)) t) (Icc u₁ (u₁+cnConeLength r u₁ ℓ)) t :=
    fun t ht => jet_hasDeriv hjlen hgc (j := 2) (by norm_num) ht
  have hCne : ENNReal.ofReal (MS + M) ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  by_cases hsAi : supNorm1 (Icc u₁ (u₁+ℓ))
      (iteratedDerivWithin 3 (fun v => r (u₁,v)) (Icc u₁ (u₁+ℓ))) = ⊤
  · rw [hsAi]; simp [ENNReal.mul_top hCne]
  by_cases hAi : holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
      (iteratedDerivWithin 3 (fun v => r (u₁,v)) (Icc u₁ (u₁+ℓ))) = ⊤
  · rw [hAi]; simp [ENNReal.mul_top hCne]
  by_cases hsBi : supNorm1 (Icc u₁ (u₁+cnConeLength r u₁ ℓ))
      (iteratedDerivWithin 3 (fun vb => cnField r u₁ ℓ r (u₁,vb))
        (Icc u₁ (u₁+cnConeLength r u₁ ℓ))) = ⊤
  · rw [hsBi]; simp [ENNReal.mul_top hCne]
  by_cases hBi : holderSemi1 (α-1/2) (Icc u₁ (u₁+cnConeLength r u₁ ℓ))
      (iteratedDerivWithin 3 (fun vb => cnField r u₁ ℓ r (u₁,vb))
        (Icc u₁ (u₁+cnConeLength r u₁ ℓ))) = ⊤
  · rw [hBi]; simp [ENNReal.mul_top hCne]
  set sA := (supNorm1 (Icc u₁ (u₁+ℓ))
      (iteratedDerivWithin 3 (fun v => r (u₁,v)) (Icc u₁ (u₁+ℓ)))).toReal with hsAdef
  set hA := (holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
      (iteratedDerivWithin 3 (fun v => r (u₁,v)) (Icc u₁ (u₁+ℓ)))).toReal with hAdef
  set sB := (supNorm1 (Icc u₁ (u₁+cnConeLength r u₁ ℓ))
      (iteratedDerivWithin 3 (fun vb => cnField r u₁ ℓ r (u₁,vb))
        (Icc u₁ (u₁+cnConeLength r u₁ ℓ)))).toReal with hsBdef
  set hB := (holderSemi1 (α-1/2) (Icc u₁ (u₁+cnConeLength r u₁ ℓ))
      (iteratedDerivWithin 3 (fun vb => cnField r u₁ ℓ r (u₁,vb))
        (Icc u₁ (u₁+cnConeLength r u₁ ℓ)))).toReal with hBdef
  have hsA0 : 0 ≤ sA := ENNReal.toReal_nonneg
  have hA0 : 0 ≤ hA := ENNReal.toReal_nonneg
  have hsB0 : 0 ≤ sB := ENNReal.toReal_nonneg
  have hB0 : 0 ≤ hB := ENNReal.toReal_nonneg
  have Pa3 : ∀ v ∈ Icc u₁ (u₁+ℓ), |iteratedDerivWithin 3 (fun w => r (u₁,w)) (Icc u₁ (u₁+ℓ)) v| ≤ sA :=
    fun v hv => abs_le_of_supNorm1 hsAi hv
  have Pb3 : ∀ w ∈ Icc u₁ (u₁+cnConeLength r u₁ ℓ),
      |iteratedDerivWithin 3 (fun vb => cnField r u₁ ℓ r (u₁,vb))
        (Icc u₁ (u₁+cnConeLength r u₁ ℓ)) w| ≤ sB :=
    fun w hw => abs_le_of_supNorm1 hsBi hw
  -- the pointwise sup of Ψ‴
  have PS : ∀ v ∈ Icc u₁ (u₁+ℓ), |iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) v| ≤
      2*K^2*(sA + 8*K^3*sB + 12*K*G*(K^2*(G + K^2*G)/4)) := fun v hv =>
    psiThird_sup_core hK hG (P1 v hv) (P2 v hv) (P3 v hv) (P4 v hv) (Pa3 v hv) (Pb3 _ (hmapJ hv))
      (hfirst v hv) (P6 v hv) (P7 v hv)
  have hSle : 2*K^2*(sA + 8*K^3*sB + 12*K*G*(K^2*(G + K^2*G)/4)) ≤ MS*(1 + sA + sB) := by
    have e : MS*(1 + sA + sB) - 2*K^2*(sA + 8*K^3*sB + 12*K*G*(K^2*(G + K^2*G)/4)) =
        2*K^2*(1 + sB + 8*K^3*(1 + sA) + 12*K*G*(K^2*(G + K^2*G)/4)*(sA + sB)) := by
      rw [hMS]; ring
    have h1 : 0 ≤ 2*K^2*(1 + sB + 8*K^3*(1 + sA) + 12*K*G*(K^2*(G + K^2*G)/4)*(sA + sB)) := by
      positivity
    linarith
  have hsup : supNorm1 (Icc u₁ (u₁+ℓ)) (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) ≤
      ENNReal.ofReal (MS*(1 + sA + sB)) :=
    supNorm1_le_of_bound fun v hv => (PS v hv).trans hSle
  have hpair : ∀ x ∈ Icc u₁ (u₁+ℓ), ∀ y ∈ Icc u₁ (u₁+ℓ), x ≠ y →
      |iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) x -
        iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) y| ≤
      M*(1 + sA + sB + hA + hB) * |x-y|^(α-1/2) := by
    intro x hx y hy _hxy
    have hd1' : |x-y| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have hdt : |x-y| ≤ |x-y|^(α-1/2) := abs_le_rpow_of_abs_le_one hβ1 hd1'
    have hΔp1 := lipschitz_of_deriv_bound D2 P2 hx hy
    have hΔa1 := lipschitz_of_deriv_bound D3 P4 hx hy
    have hΔp2 := lipschitz_of_deriv_bound D4 PS hx hy
    have hΔa3 := pair_of_holderSemi1 hAi hx hy
    have hΨlip : |coneGauge r u₁ ℓ x - coneGauge r u₁ ℓ y| ≤ 2*K*|x-y| :=
      lipschitz_of_deriv_bound D1 (fun t ht => by
        rw [abs_of_pos ((by positivity : (0:ℝ) < 2/K).trans_le (P1 t ht).1)]
        exact (P1 t ht).2) hx hy
    have hΔb2 : |iteratedDerivWithin 2 (fun vb => cnField r u₁ ℓ r (u₁,vb))
          (Icc u₁ (u₁+cnConeLength r u₁ ℓ)) (coneGauge r u₁ ℓ x) -
        iteratedDerivWithin 2 (fun vb => cnField r u₁ ℓ r (u₁,vb))
          (Icc u₁ (u₁+cnConeLength r u₁ ℓ)) (coneGauge r u₁ ℓ y)| ≤ sB*(2*K)*|x-y| := by
      have h0 := lipschitz_of_deriv_bound D5 Pb3 (hmapJ hx) (hmapJ hy)
      calc _ ≤ sB * |coneGauge r u₁ ℓ x - coneGauge r u₁ ℓ y| := h0
        _ ≤ sB * (2*K*|x-y|) := mul_le_mul_of_nonneg_left hΨlip hsB0
        _ = sB*(2*K)*|x-y| := by ring
    have hΔb0 := pair_of_holderSemi1 hBi (hmapJ hx) (hmapJ hy)
    have hpow : |coneGauge r u₁ ℓ x - coneGauge r u₁ ℓ y|^(α-1/2) ≤
        (1+2*K)*|x-y|^(α-1/2) := by
      calc |coneGauge r u₁ ℓ x - coneGauge r u₁ ℓ y|^(α-1/2)
          ≤ (2*K*|x-y|)^(α-1/2) := Real.rpow_le_rpow (abs_nonneg _) hΨlip hβ0
        _ = (2*K)^(α-1/2)*|x-y|^(α-1/2) := Real.mul_rpow (by positivity) (abs_nonneg _)
        _ ≤ (1+2*K)*|x-y|^(α-1/2) := by
          gcongr
          exact rpow_le_one_add (by positivity) hβ0 hβ1
    have hΔb3 : |iteratedDerivWithin 3 (fun vb => cnField r u₁ ℓ r (u₁,vb))
          (Icc u₁ (u₁+cnConeLength r u₁ ℓ)) (coneGauge r u₁ ℓ x) -
        iteratedDerivWithin 3 (fun vb => cnField r u₁ ℓ r (u₁,vb))
          (Icc u₁ (u₁+cnConeLength r u₁ ℓ)) (coneGauge r u₁ ℓ y)| ≤
        hB*(1+2*K)*|x-y|^(α-1/2) := by
      calc _ ≤ hB * |coneGauge r u₁ ℓ x - coneGauge r u₁ ℓ y|^(α-1/2) := hΔb0
        _ ≤ hB * ((1+2*K)*|x-y|^(α-1/2)) := mul_le_mul_of_nonneg_left hpow hB0
        _ = hB*(1+2*K)*|x-y|^(α-1/2) := by ring
    exact hcore hsA0 hsB0 hA0 hB0 (abs_nonneg _) hdt (P1 x hx) (P1 y hy) (P2 x hx) (P2 y hy)
      (P3 x hx) (P3 y hy) (P4 x hx) (P4 y hy) (Pa3 y hy) (Pb3 _ (hmapJ hx)) (Pb3 _ (hmapJ hy))
      (hfirst x hx) (hfirst y hy) (P6 x hx) (P6 y hy) (P7 x hx) (P7 y hy)
      hΔp1 hΔa1 hΔp2 hΔb2 hΔa3 hΔb3
  have hhol := holderSemi1_le_of_pair_bound hpair
  have hsum : MS*(1 + sA + sB) + M*(1 + sA + sB + hA + hB) ≤ (MS + M)*(1 + sA + hA + sB + hB) := by
    have h1 : 0 ≤ MS*(hA + hB) := mul_nonneg hMS0 (by positivity)
    have e : (MS + M)*(1 + sA + hA + sB + hB) - (MS*(1 + sA + sB) + M*(1 + sA + sB + hA + hB)) =
        MS*(hA + hB) := by ring
    linarith
  calc _ ≤ ENNReal.ofReal (MS*(1 + sA + sB)) + ENNReal.ofReal (M*(1 + sA + sB + hA + hB)) :=
        add_le_add hsup hhol
    _ = ENNReal.ofReal (MS*(1 + sA + sB) + M*(1 + sA + sB + hA + hB)) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal ((MS + M)*(1 + sA + hA + sB + hB)) := ENNReal.ofReal_le_ofReal hsum
    _ = _ := by
        rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add (by positivity) hB0,
          ENNReal.ofReal_add (by positivity) hsB0, ENNReal.ofReal_add (by positivity) hA0,
          ENNReal.ofReal_add zero_le_one hsA0, ENNReal.ofReal_one, hsAdef, hAdef, hsBdef, hBdef,
          ENNReal.ofReal_toReal hsAi, ENNReal.ofReal_toReal hAi, ENNReal.ofReal_toReal hsBi,
          ENNReal.ofReal_toReal hBi]

end CriticalCollapse.Gc217
