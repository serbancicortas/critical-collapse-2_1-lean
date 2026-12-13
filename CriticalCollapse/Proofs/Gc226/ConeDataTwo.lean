module

public import CriticalCollapse.Proofs.Gc226.ConeBarThird
public import CriticalCollapse.Proofs.Gc226.PsiThirdPoint
public import CriticalCollapse.Proofs.Gc226.YTwoLip
public import CriticalCollapse.Proofs.Gc217.ConeDataJets
public import CriticalCollapse.Proofs.Ctx202.GaugeNorms

@[expose] public section

/-!
# CTX-GC(c), second bullet

`‖d^cn‖_𝒴 ≤ C(K)(1 + ‖d‖_𝒴 + |∂_v³r(u₁,·)|) + C(K) ℓ^{1−β} T^cn`.

Source: L.689-691 (statement), L.705-706 (step 5:
`(d∘χ)″ = d″(χ)χ′² + d′(χ)χ″`, first term re-chained as in CTX-Y3′ step 2, second Lipschitz
with constant `≤ C(|d|₂ + |χ‴|)`, `𝒴`-seminorm of a Lipschitz function `≤ ℓ^{1−β}·Lip`,
`|χ‴| ≤ C(|∂_v³r(u₁,·)| + T^cn)`). Carriers: `Ctx202.coneYSize` (extended source `𝒴`
size with within-interval derivatives), `Ctx202.modelConeData`, `Ctx202.cnConeData`,
`Ctx202.cnConeLength`, `Ctx202.topCn` (`T^cn`), `ZClass.supNorm1`.
-/

namespace CriticalCollapse.Gc226

open Set ZClass YClass CtxGs187 Ctx202 CtxSmall3 CentreExt CextO2 BdBondi Loc4 Loc4b DoubleNull
  Gc217
open scoped ENNReal

/-- CTX-GC(c), bookkeeping: a finite extended weighted size
gives a bounded weighted quotient set. -/
theorem wSet_bdd_of_coneWeightedSize {n : ℕ} {α ℓ : ℝ} {f : ℝ → ℝ}
    (hw : coneWeightedSize n α ℓ f ≠ ⊤) : BddAbove (wSet n α ℓ f) := by
  refine ⟨(coneWeightedSize n α ℓ f).toReal, ?_⟩
  rintro z ⟨x,y,hx,hxl,hy,hyl,hd,hnear,rfl⟩
  apply (ENNReal.ofReal_le_iff_le_toReal hw).1
  unfold coneWeightedSize
  exact le_iSup₂_of_le x ⟨hx,hxl⟩ (le_iSup₂_of_le y ⟨hy,hyl⟩ (le_iSup_of_le ⟨hd,hnear⟩ le_rfl))

/-- CTX-GC(c), per-triangle composition step: for a source
development and centre triangle as in GC(c), if the model datum `d` is in `𝒴_α([0,ℓ])` and
`|∂_v³r(u₁,·)| ≤ sA`, then `d^cn ∈ 𝒴_α` with the composition bound of `yTwo_comp_lip`, where
`c = (2K)⁻¹`, `|χ″| ≤ M = 2G(K/2)³`, and `χ″` is Lipschitz with constant
`B = S₃(K/2)⁴ + 2G·3(K/2)²·(K²/4)(2G)(K/2)`, `S₃ = 2K²(sA + 8K³T^cn + 12KG(K²(G+K²G)/4))`,
`G = |geometryBound K a |Λ||` (the step-0 constant). -/
theorem coneData_two_comp {Λ R a K α u₁ ℓ sA G c : ℝ} {N : ℕ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hK : 0 < K) (hα : 1/2 < α) (hα1 : α < 1) (hGdef : G = |geometryBound K a (|Λ|)|)
    (hcdef : c = (2*K)⁻¹) (hN : 0 < N) (hNc : 2 ≤ c^2*(N:ℝ))
    (hΛ : Λ < 0) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D)
    (hfY : MemY α ℓ (modelConeData φ u₁))
    (Pa3 : ∀ v ∈ Icc u₁ (u₁+ℓ),
      |iteratedDerivWithin 3 (fun w => r (u₁,w)) (Icc u₁ (u₁+ℓ)) v| ≤ sA) :
    MemY α (cnConeLength r u₁ ℓ) (cnConeData r φ u₁ ℓ) ∧
    yNorm α (cnConeLength r u₁ ℓ) (cnConeData r φ u₁ ℓ) ≤
      (1+c⁻¹+(c⁻¹)^2+2*G*(K/2)^3)*ckNorm 2 ℓ (modelConeData φ u₁) +
        ((c⁻¹)^2*((N:ℝ)*(c⁻¹)^α/(c/2)^(1/2:ℝ))*ySemi α ℓ (modelConeData φ u₁)+
        (cnConeLength r u₁ ℓ)^(3/2-α)*(3*c⁻¹*(2*G*(K/2)^3)*
          supNorm ℓ (iteratedDerivWithin 2 (modelConeData φ u₁) (Icc 0 ℓ))+
          ((2*K^2*(sA + 8*K^3*topCn Ω r φ u₁ ℓ + 12*K*G*(K^2*(G + K^2*G)/4)))*(K/2)*(K/2)^3 +
            2*G*(3*(K/2)^2)*(K^2/4*(2*G)*(K/2)))*
          supNorm ℓ (iteratedDerivWithin 1 (modelConeData φ u₁) (Icc 0 ℓ)))) := by
  subst hGdef hcdef
  have hc : 0 < (2*K)⁻¹ := by positivity
  have hci : ((2*K)⁻¹)⁻¹ = 2*K := inv_inv _
  obtain ⟨hlen0, -, hχ0, hmap, -, hχd, hqb, -, -⟩ := coneInverse_facts hdev hb hℓ hsub
  obtain ⟨hq2d, hq2b, hq2lip⟩ := coneInverse_second hdev hb hℓ hsub
  let len := cnConeLength r u₁ ℓ
  let Ψ := coneGauge r u₁ ℓ
  let I := Icc u₁ (u₁+ℓ)
  let χ := Function.invFunOn Ψ I
  let g : ℝ → ℝ := fun x => χ (u₁+x) - u₁
  have hcb : u₁ < u₁+ℓ := by linarith
  have hQ := uniqueDiffOn_centreTriangle hcb
  have hQD : centreTriangle u₁ (u₁+ℓ) ⊆ D := fun p hp => (hsub hp).2.2.2
  have hs := hdev.2.2.2.2.2.1
  have hsQ := Model2.isDoubleNullSolution_mono hs hQD hQ
  have hcQ := C3Gauge.loc4Gauge_regularCentre_restrict hs (regularCentre_of_development hdev) hQD hQ
  obtain ⟨hgd,hfc,-,-,-,-,-,-,-⟩ := C3Gauge.loc4Gauge_transport hcb hsQ hcQ
  change IsIncrDiffeoOn 3 Ψ χ I (Ψ '' I) at hgd
  change Ψ u₁ = u₁ at hfc
  have he : u₁+len = Ψ (u₁+ℓ) := by
    change u₁ + cnConeLength r u₁ ℓ = coneGauge r u₁ ℓ (u₁+ℓ)
    rw [cnConeLength]; ring
  have hJ : Ψ '' I = Icc u₁ (u₁+len) := by
    rw [he]
    simpa only [hfc] using
      hgd.contDiffOn.continuousOn.image_Icc_of_monotoneOn hcb.le hgd.strictMonoOn.monotoneOn
  have hmJ : MapsTo (fun x : ℝ => u₁+x) (Icc 0 len) (Ψ '' I) := by
    rw [hJ]; intro x hx; constructor <;> linarith [hx.1,hx.2]
  have hgreg : ContDiffOn ℝ 2 g (Icc 0 len) :=
    ((hgd.contDiffOn_inv.of_le (by norm_num)).comp (contDiffOn_const.add contDiffOn_id) hmJ).sub
      contDiffOn_const
  have hg0 : g 0 = 0 := hχ0
  have hg1 : EqOn (iteratedDerivWithin 1 g (Icc 0 len))
      (fun x => (derivWithin Ψ I (χ (u₁+x)))⁻¹) (Icc 0 len) := by
    intro x hx
    rw [iteratedDerivWithin_one]
    exact (hχd x hx).derivWithin (uniqueDiffOn_Icc hlen0 x hx)
  have hg2 : ∀ x ∈ Icc 0 len, iteratedDerivWithin 2 g (Icc 0 len) x =
      -(derivWithin (derivWithin Ψ I) I (χ (u₁+x))) * ((derivWithin Ψ I (χ (u₁+x)))⁻¹)^3 := by
    intro x hx
    rw [iteratedDerivWithin_succ, derivWithin_congr hg1 (hg1 hx)]
    exact (hq2d x hx).derivWithin (uniqueDiffOn_Icc hlen0 x hx)
  have hd : ∀ z ∈ Icc 0 len, (2*K)⁻¹ ≤ derivWithin g (Icc 0 len) z ∧
      derivWithin g (Icc 0 len) z ≤ ((2*K)⁻¹)⁻¹ := by
    intro z hz
    have h1 := hg1 hz
    rw [iteratedDerivWithin_one] at h1
    rw [h1, hci]
    exact ⟨(hqb z hz).1, (hqb z hz).2.trans (by linarith)⟩
  have hdd : ∀ z ∈ Icc 0 len, |iteratedDerivWithin 2 g (Icc 0 len) z| ≤
      2*|geometryBound K a (|Λ|)| *(K/2)^3 := by
    intro z hz
    rw [hg2 z hz]
    exact hq2b z hz
  have Pb3 := coneBar_third_le_topCn hΛ hdev hℓ hsub
  have hS3 := psiThird_pointwise hK hΛ hdev hb hℓ hsub Pa3 Pb3
  have e1 : iteratedDerivWithin 1 Ψ I = derivWithin Ψ I := iteratedDerivWithin_one
  have e2 : iteratedDerivWithin 2 Ψ I = derivWithin (derivWithin Ψ I) I := by
    funext s; rw [iteratedDerivWithin_succ, e1]
  have hS3' : ∀ t ∈ I, |derivWithin (derivWithin (derivWithin Ψ I) I) I t| ≤
      2*K^2*(sA + 8*K^3*topCn Ω r φ u₁ ℓ + 12*K*|geometryBound K a (|Λ|)| *
        (K^2*(|geometryBound K a (|Λ|)| + K^2*|geometryBound K a (|Λ|)|)/4)) := by
    intro t ht
    have h := hS3 t ht
    rwa [iteratedDerivWithin_succ, e2] at h
  have hlip := hq2lip _ hS3'
  have hB : 0 ≤ (2*K^2*(sA + 8*K^3*topCn Ω r φ u₁ ℓ + 12*K*|geometryBound K a (|Λ|)| *
        (K^2*(|geometryBound K a (|Λ|)| + K^2*|geometryBound K a (|Λ|)|)/4)))*(K/2)*(K/2)^3 +
      2*|geometryBound K a (|Λ|)| *(3*(K/2)^2)*(K^2/4*(2*|geometryBound K a (|Λ|)|)*(K/2)) := by
    have hsA : 0 ≤ sA := (abs_nonneg _).trans (Pa3 u₁ ⟨le_rfl, hcb.le⟩)
    have hT := Loc4Tame157.topTripleNorm_nonneg 2 (rhoTDomain (cnNullDomain r u₁ ℓ))
      (cnTriple Ω r φ u₁ ℓ)
    change 0 ≤ topCn Ω r φ u₁ ℓ at hT
    positivity
  have hlip' : ∀ x ∈ Icc 0 len, ∀ y ∈ Icc 0 len,
      |iteratedDerivWithin 2 g (Icc 0 len) x - iteratedDerivWithin 2 g (Icc 0 len) y| ≤
      ((2*K^2*(sA + 8*K^3*topCn Ω r φ u₁ ℓ + 12*K*|geometryBound K a (|Λ|)| *
        (K^2*(|geometryBound K a (|Λ|)| + K^2*|geometryBound K a (|Λ|)|)/4)))*(K/2)*(K/2)^3 +
      2*|geometryBound K a (|Λ|)| *(3*(K/2)^2)*(K^2/4*(2*|geometryBound K a (|Λ|)|)*(K/2)))*|x-y| := by
    intro x hx y hy
    rw [hg2 x hx, hg2 y hy]
    exact hlip x hx y hy
  have hfun : cnConeData r φ u₁ ℓ = modelConeData φ u₁ ∘ g := by
    funext x
    simp only [cnConeData, modelConeData, Function.comp_apply, g, χ, Ψ, I, add_sub_cancel]
  rw [hfun]
  exact yTwo_comp_lip ⟨by linarith, by linarith⟩ hc hN hNc (by positivity) hB hℓ hlen0 hfY hgreg
    hg0 hmap hd hdd hlip'

/-- CTX-GC(c), constant bookkeeping for the second bullet. -/
theorem levelTwo_arith {T S sA Tc lp ℓp F1 F2 Pk c0 b0 b1 K M ci A yN : ℝ}
    (hT : 0 ≤ T) (hS : 0 ≤ S) (hsA : 0 ≤ sA) (hTc : 0 ≤ Tc) (_hlp0 : 0 ≤ lp) (hℓp0 : 0 ≤ ℓp)
    (hF1 : 0 ≤ F1) (hF2 : 0 ≤ F2) (hPk : 0 ≤ Pk) (hc0 : 0 ≤ c0) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hci : 0 ≤ ci) (hA : 0 ≤ A)
    (hyN : yN ≤ (1+ci+ci^2+M)*T + (ci^2*A*S + lp*(3*ci*M*F2 +
      (b1*(2*K^2)*(sA+c0) + b0 + b1*(2*K^2*(8*K^3))*Tc)*F1)))
    (hlp : lp ≤ Pk*ℓp) (hℓp1 : ℓp ≤ 1) (hF2T : F2 ≤ T) (hF1K : F1 ≤ K) :
    yN ≤ ((1+ci+ci^2+M) + ci^2*A + Pk*(3*ci*M) + Pk*K*(b1*(2*K^2)*(1+c0)+b0) +
        Pk*K*(b1*(2*K^2*(8*K^3))) + 1)*(1+(T+S)+sA) +
      ((1+ci+ci^2+M) + ci^2*A + Pk*(3*ci*M) + Pk*K*(b1*(2*K^2)*(1+c0)+b0) +
        Pk*K*(b1*(2*K^2*(8*K^3))) + 1)*(ℓp*Tc) := by
  have hk1 : 0 ≤ 1+ci+ci^2+M := by positivity
  have hk2 : 0 ≤ ci^2*A := by positivity
  have hk3 : 0 ≤ Pk*(3*ci*M) := by positivity
  have hk4 : 0 ≤ Pk*K*(b1*(2*K^2)*(1+c0)+b0) := by positivity
  have hk5 : 0 ≤ Pk*K*(b1*(2*K^2*(8*K^3))) := by positivity
  have hlp1 : lp ≤ Pk := hlp.trans (by nlinarith)
  have t3 : lp*(3*ci*M*F2) ≤ Pk*(3*ci*M)*T := by
    have := mul_le_mul hlp1 (mul_le_mul_of_nonneg_left hF2T (by positivity : 0 ≤ 3*ci*M))
      (by positivity) hPk
    linarith
  set Bv := b1*(2*K^2)*(sA+c0) + b0 + b1*(2*K^2*(8*K^3))*Tc with hBv
  have hBv0 : 0 ≤ Bv := by positivity
  have t4 : lp*(Bv*F1) ≤ (Pk*ℓp)*(Bv*K) :=
    mul_le_mul hlp (mul_le_mul_of_nonneg_left hF1K hBv0) (by positivity) (by positivity)
  have e4 : (Pk*ℓp)*(Bv*K) = ℓp*(Pk*K*(b1*(2*K^2)*(sA+c0)+b0)) +
      Pk*K*(b1*(2*K^2*(8*K^3)))*(ℓp*Tc) := by rw [hBv]; ring
  have h3 : ℓp*(Pk*K*(b1*(2*K^2)*(sA+c0)+b0)) ≤ Pk*K*(b1*(2*K^2)*(sA+c0)+b0) := by
    have := mul_le_mul_of_nonneg_right hℓp1 (by positivity : 0 ≤ Pk*K*(b1*(2*K^2)*(sA+c0)+b0))
    linarith
  have h5 : b1*(2*K^2)*(sA+c0)+b0 ≤ (b1*(2*K^2)*(1+c0)+b0)*(1+sA) := by
    have h0 : 0 ≤ b1*(2*K^2) := by positivity
    have e : (b1*(2*K^2)*(1+c0)+b0)*(1+sA) - (b1*(2*K^2)*(sA+c0)+b0) =
        b1*(2*K^2)*(1 + c0*sA) + b0*sA := by ring
    have : 0 ≤ b1*(2*K^2)*(1 + c0*sA) + b0*sA := by positivity
    linarith
  have h4 : Pk*K*(b1*(2*K^2)*(sA+c0)+b0) ≤ Pk*K*(b1*(2*K^2)*(1+c0)+b0)*(1+sA) := by
    have := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ Pk*K)
    linarith
  have hsplit : lp*(3*ci*M*F2 + Bv*F1) = lp*(3*ci*M*F2) + lp*(Bv*F1) := by ring
  rw [hsplit] at hyN
  have hk5T : 0 ≤ Pk*K*(b1*(2*K^2*(8*K^3)))*(ℓp*Tc) := by positivity
  have p1 : (1+ci+ci^2+M)*T ≤ (1+ci+ci^2+M)*(1+(T+S)+sA) :=
    mul_le_mul_of_nonneg_left (by linarith) hk1
  have p2 : ci^2*A*S ≤ ci^2*A*(1+(T+S)+sA) := mul_le_mul_of_nonneg_left (by linarith) hk2
  have p3 : Pk*(3*ci*M)*T ≤ Pk*(3*ci*M)*(1+(T+S)+sA) := mul_le_mul_of_nonneg_left (by linarith) hk3
  have p4 : Pk*K*(b1*(2*K^2)*(1+c0)+b0)*(1+sA) ≤ Pk*K*(b1*(2*K^2)*(1+c0)+b0)*(1+(T+S)+sA) :=
    mul_le_mul_of_nonneg_left (by linarith) hk4
  have p5 : 0 ≤ (Pk*K*(b1*(2*K^2*(8*K^3))) + 1)*(1+(T+S)+sA) := by positivity
  have p6 : Pk*K*(b1*(2*K^2*(8*K^3)))*(ℓp*Tc) ≤
      ((1+ci+ci^2+M) + ci^2*A + Pk*(3*ci*M) + Pk*K*(b1*(2*K^2)*(1+c0)+b0) +
        Pk*K*(b1*(2*K^2*(8*K^3))) + 1)*(ℓp*Tc) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have e : ((1+ci+ci^2+M) + ci^2*A + Pk*(3*ci*M) + Pk*K*(b1*(2*K^2)*(1+c0)+b0) +
        Pk*K*(b1*(2*K^2*(8*K^3))) + 1)*(1+(T+S)+sA) =
      (1+ci+ci^2+M)*(1+(T+S)+sA) + ci^2*A*(1+(T+S)+sA) + Pk*(3*ci*M)*(1+(T+S)+sA) +
      Pk*K*(b1*(2*K^2)*(1+c0)+b0)*(1+(T+S)+sA) +
      (Pk*K*(b1*(2*K^2*(8*K^3))) + 1)*(1+(T+S)+sA) := by ring
  linarith

/-- CTX-GC, clause (c), second bullet: in the §2.7
model-gauge setting (development, `Λ < 0`, (K) on the region `Δ(0,a)`), for every centre
triangle `Δ(u₁,u₁+ℓ)`, `0 < ℓ ≤ 1`, in the region, the vertex-cone datum `d = φ(u₁,·)` and its
centre-normalised version `d^cn = d ∘ Ψ⁻¹` satisfy
`‖d^cn‖_𝒴 ≤ C(1 + ‖d‖_𝒴 + |∂_v³r(u₁,·)|) + C ℓ^{1−β} T^cn`, `β = α − 1/2`
(`𝒴` with exponent `α`, weight `x^{1/2}`, on `[0,ℓ]` resp. `[0,Ψ(u₁+ℓ)−u₁]`;
`|∂_v³r(u₁,·)|` the sup over `[u₁,u₁+ℓ]`). The constant depends only on `(K,a,|Λ|,α)` and is
fixed before the fields and the triangle. Extended norms: no finiteness premise. -/
theorem ctxGc_coneData_levelTwo (K a L α : ℝ) (hK : 0 < K) (hα : 1/2 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Λ R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ) (u₁ ℓ : ℝ),
      Λ < 0 → |Λ| = L → IsDevelopment 2 Λ R d D Ω r φ →
      LowerBounds K (lowerRegion a D) D Ω r φ →
      0 < ℓ → ℓ ≤ 1 → centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D →
      coneYSize α (cnConeLength r u₁ ℓ) (cnConeData r φ u₁ ℓ) ≤
        ENNReal.ofReal C * (1 + coneYSize α ℓ (modelConeData φ u₁) +
          supNorm1 (Icc u₁ (u₁+ℓ)) (iteratedDerivWithin 3 (fun v => r (u₁,v)) (Icc u₁ (u₁+ℓ)))) +
        ENNReal.ofReal C * ENNReal.ofReal (ℓ^(1-(α-1/2)) * topCn Ω r φ u₁ ℓ) := by
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = |geometryBound K a L| := ⟨_, rfl⟩
  have hG : 0 ≤ G := by rw [hGdef]; exact abs_nonneg _
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (2*K)⁻¹ := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcdef]; positivity
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌈8*K^2⌉₊ + 1 := ⟨_, rfl⟩
  have hN : 0 < N := by rw [hNdef]; exact Nat.succ_pos _
  have hNc : 2 ≤ c^2*(N:ℝ) := by
    have h1 : 8*K^2 ≤ (N:ℝ) := by
      rw [hNdef]; push_cast; linarith [Nat.le_ceil (8*K^2)]
    have h2 : c^2*(8*K^2) = 2 := by rw [hcdef]; field_simp; ring
    have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg c)
    linarith
  obtain ⟨p, hpdef⟩ : ∃ p : ℝ, p = 1-(α-1/2) := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hpdef]; linarith
  obtain ⟨Pk, hPkdef⟩ : ∃ Pk : ℝ, Pk = (2*K)^p := ⟨_, rfl⟩
  have hPk : 0 ≤ Pk := by rw [hPkdef]; exact Real.rpow_nonneg (by positivity) _
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = 2*G*(K/2)^3 := ⟨_, rfl⟩
  obtain ⟨c0, hc0def⟩ : ∃ c0 : ℝ, c0 = 12*K*G*(K^2*(G + K^2*G)/4) := ⟨_, rfl⟩
  obtain ⟨b1, hb1def⟩ : ∃ b1 : ℝ, b1 = (K/2)*(K/2)^3 := ⟨_, rfl⟩
  obtain ⟨b0, hb0def⟩ : ∃ b0 : ℝ, b0 = 2*G*(3*(K/2)^2)*(K^2/4*(2*G)*(K/2)) := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = (N:ℝ)*(c⁻¹)^α/(c/2)^(1/2:ℝ) := ⟨_, rfl⟩
  have hM : 0 ≤ M := by rw [hMdef]; positivity
  have hc0 : 0 ≤ c0 := by rw [hc0def]; positivity
  have hb1 : 0 ≤ b1 := by rw [hb1def]; positivity
  have hb0 : 0 ≤ b0 := by rw [hb0def]; positivity
  have hA : 0 ≤ A := by rw [hAdef]; positivity
  have hci : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = (1+c⁻¹+(c⁻¹)^2+M) + (c⁻¹)^2*A + Pk*(3*c⁻¹*M) +
      Pk*K*(b1*(2*K^2)*(1+c0)+b0) + Pk*K*(b1*(2*K^2*(8*K^3))) + 1 := ⟨_, rfl⟩
  have hC : 0 < C := by rw [hCdef]; positivity
  refine ⟨C, hC, ?_⟩
  intro Λ R d D Ω r φ u₁ ℓ hΛ hL hdev hb hℓ hℓ1 hsub
  have hCne : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  by_cases hYi : coneYSize α ℓ (modelConeData φ u₁) = ⊤
  · rw [hYi]; simp [ENNReal.mul_top hCne]
  by_cases hsAi : supNorm1 (Icc u₁ (u₁+ℓ))
      (iteratedDerivWithin 3 (fun v => r (u₁,v)) (Icc u₁ (u₁+ℓ))) = ⊤
  · rw [hsAi]; simp [ENNReal.mul_top hCne]
  obtain ⟨hdm, hscal⟩ := coneModel_scalar hdev hb hℓ hsub
  have hwf : coneWeightedSize 2 α ℓ (modelConeData φ u₁) ≠ ⊤ := by
    unfold coneYSize at hYi
    exact (ENNReal.add_ne_top.mp hYi).2
  have hfY : MemY α ℓ (modelConeData φ u₁) := ⟨hdm, wSet_bdd_of_coneWeightedSize hwf⟩
  obtain ⟨sA, hsAdef⟩ : ∃ sA : ℝ, sA = (supNorm1 (Icc u₁ (u₁+ℓ))
      (iteratedDerivWithin 3 (fun v => r (u₁,v)) (Icc u₁ (u₁+ℓ)))).toReal := ⟨_, rfl⟩
  have hsA0 : 0 ≤ sA := by rw [hsAdef]; exact ENNReal.toReal_nonneg
  have Pa3 : ∀ v ∈ Icc u₁ (u₁+ℓ),
      |iteratedDerivWithin 3 (fun w => r (u₁,w)) (Icc u₁ (u₁+ℓ)) v| ≤ sA :=
    fun v hv => by rw [hsAdef]; exact abs_le_of_supNorm1 hsAi hv
  have hGΛ : G = |geometryBound K a (|Λ|)| := by rw [hL, hGdef]
  obtain ⟨hcY, hyN⟩ := coneData_two_comp hK hα hα1 hGΛ hcdef hN hNc hΛ hdev hb hℓ hsub hfY Pa3
  have hlen0 := (coneInverse_facts hdev hb hℓ hsub).1
  have hlenle := (coneInverse_facts hdev hb hℓ hsub).2.1
  have hTc := Loc4Tame157.topTripleNorm_nonneg 2 (rhoTDomain (cnNullDomain r u₁ ℓ))
    (cnTriple Ω r φ u₁ ℓ)
  change 0 ≤ topCn Ω r φ u₁ ℓ at hTc
  have hF2T : supNorm ℓ (iteratedDerivWithin 2 (modelConeData φ u₁) (Icc 0 ℓ)) ≤
      ckNorm 2 ℓ (modelConeData φ u₁) := by
    apply Real.sSup_le _ ckNorm_nonneg
    rintro z ⟨x,hx,rfl⟩
    exact abs_le_ckNorm (j := 2) hfY.1 le_rfl hx
  have hF1K : supNorm ℓ (iteratedDerivWithin 1 (modelConeData φ u₁) (Icc 0 ℓ)) ≤ K := by
    apply Real.sSup_le _ hK.le
    rintro z ⟨x,hx,rfl⟩
    rw [iteratedDerivWithin_one]
    exact hscal x hx
  have hpe : (3/2-α) = p := by rw [hpdef]; ring
  have hlp : (cnConeLength r u₁ ℓ)^(3/2-α) ≤ Pk*ℓ^p := by
    rw [hpe, hPkdef, ← Real.mul_rpow (by positivity) hℓ.le]
    exact Real.rpow_le_rpow hlen0.le (by linarith) hp0
  have hB : (2*K^2*(sA + 8*K^3*topCn Ω r φ u₁ ℓ + 12*K*G*(K^2*(G + K^2*G)/4)))*(K/2)*(K/2)^3 +
      2*G*(3*(K/2)^2)*(K^2/4*(2*G)*(K/2)) =
      b1*(2*K^2)*(sA+c0) + b0 + b1*(2*K^2*(8*K^3))*topCn Ω r φ u₁ ℓ := by
    rw [hb1def, hb0def, hc0def]; ring
  rw [hB, ← hMdef, ← hAdef] at hyN
  have hreal := levelTwo_arith ckNorm_nonneg (wSemi_nonneg (m := 2) (α := α) (ℓ := ℓ)
    (f := modelConeData φ u₁)) hsA0 hTc (Real.rpow_nonneg hlen0.le _)
    (Real.rpow_nonneg hℓ.le p) supNorm_nonneg supNorm_nonneg hPk hc0 hb0 hb1 hK.le hM hci hA hyN
    hlp (Real.rpow_le_one hℓ.le hℓ1 hp0) hF2T hF1K
  rw [← hCdef] at hreal
  rw [coneYSize_eq hcY, coneYSize_eq hfY, ← ENNReal.ofReal_toReal hsAi, ← hsAdef, ← hpdef]
  calc ENNReal.ofReal (yNorm α (cnConeLength r u₁ ℓ) (cnConeData r φ u₁ ℓ)) ≤
      ENNReal.ofReal (C*(1+(ckNorm 2 ℓ (modelConeData φ u₁) + ySemi α ℓ (modelConeData φ u₁))+sA) +
        C*(ℓ^p*topCn Ω r φ u₁ ℓ)) := ENNReal.ofReal_le_ofReal hreal
    _ = _ := by
        have hT0 : 0 ≤ ckNorm 2 ℓ (modelConeData φ u₁) := ckNorm_nonneg
        have hS0 : 0 ≤ ySemi α ℓ (modelConeData φ u₁) := wSemi_nonneg
        have hY0 : 0 ≤ ckNorm 2 ℓ (modelConeData φ u₁) + ySemi α ℓ (modelConeData φ u₁) :=
          add_nonneg hT0 hS0
        have hlT : 0 ≤ ℓ^p*topCn Ω r φ u₁ ℓ := mul_nonneg (Real.rpow_nonneg hℓ.le p) hTc
        have h1 : 0 ≤ 1+(ckNorm 2 ℓ (modelConeData φ u₁) + ySemi α ℓ (modelConeData φ u₁))+sA := by
          linarith
        rw [ENNReal.ofReal_add (mul_nonneg hC.le h1) (mul_nonneg hC.le hlT),
          ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul hC.le,
          ENNReal.ofReal_add (by linarith) hsA0,
          ENNReal.ofReal_add zero_le_one hY0, ENNReal.ofReal_one]
        rfl

end CriticalCollapse.Gc226
