module

public import CriticalCollapse.Proofs.Gc229.LogGauge

@[expose] public section

/-!
# CTX-GC(b), second bullet: the lapse summand `[∂²ω]_β` of `top₂`

Source: L.688 (statement (b), second bullet), L.698-701:
`ω = ω̄∘(Ψ×Ψ) + log Ψ′(u) + log Ψ′(v)`, so
`∂_a∂_bω = ∂_a∂_b(ω̄∘Φ) + τ_bτ_a(log Ψ′)″(t−ρ) + (log Ψ′)″(t+ρ)` (`τ = ∓1`). The first summand is
`Gc229.fieldSecond_core` with `f̄ = ω̄`; the gauge summand is `Gc229.logDerivTwo_bounds`
(step 4: β-seminorm `≤ C([Ψ‴]_β + |Ψ‴|)`).
-/

namespace CriticalCollapse.Gc229

open Set ZClass CtxGs187 Ctx202 CtxSmall3 CentreExt CextO2 BdBondi Loc4 Loc4b DoubleNull Gc217
  Gc226
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/--: the β-seminorm depends only on the values on its domain. -/
theorem holderSemi_congr_on {β : ℝ} {S : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (h : EqOn f g S) :
    holderSemi β S f = holderSemi β S g := by
  unfold ZClass.holderSemi
  exact iSup_congr fun p => iSup_congr fun hp => iSup_congr fun q => iSup_congr fun hq => by
    rw [h hp, h hq]

/-- Graph node CTX-GC(b), lapse second-order step on one triangle:
in the §2.7 setting (development, `Λ < 0`, `0 ≤ a`, (K) on the region), for a centre triangle
`Δ(u₁,u₁+ℓ)`, `0 < ℓ ≤ 1`, in the region, with finite `Z₂^cn`, `sup|Ψ‴|` and `[Ψ‴]_β`, every
second `(ρ,t)` partial of the model lapse `ω = log Ω` satisfies
`|∂_a∂_bω| ≤ 2(8K²T + 2Gκ) + 2E₀` and
`[∂_a∂_bω]_β ≤ 2(4K(2K C_c Z₂ + 16G T) + 64GKT + 8κP₃ + 16√2KTG) + 4E₁`, with
`E₀ = P₃K/2 + G²K²`, `E₁ = P₃K²G/2 + KH₃/2 + 2K³G³ + K²GP₃`, `T = T^cn`, `P₃ = sup|Ψ‴|`,
`H₃ = [Ψ‴]_β`. -/
theorem omegaSecond_core {Λ R a K u₁ ℓ α G c : ℝ} {N : ℕ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hK : 0 < K) (ha : 0 ≤ a) (hα : 1/2 < α) (hα1 : α < 1)
    (hGdef : G = |geometryBound K a (|Λ|)|) (hcdef : c = (2*K)⁻¹) (hNc : 2 ≤ c^2*(N:ℝ))
    (hΛ : Λ < 0) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D)
    (hZ : zTwoCn α Ω r φ u₁ ℓ ≠ ⊤)
    (hP3 : supNorm1 (Icc u₁ (u₁+ℓ)) (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) ≠ ⊤)
    (hH3 : holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
      (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) ≠ ⊤)
    (aa bb : Bool) :
    let S := rhoTDomain (centreTriangle u₁ (u₁+ℓ))
    let Tc := topCn Ω r φ u₁ ℓ
    let Z2 := (zTwoCn α Ω r φ u₁ ℓ).toReal
    let P3 := (supNorm1 (Icc u₁ (u₁+ℓ))
      (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)))).toReal
    let H3 := (holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
      (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)))).toReal
    let κ := kappaWitness K G (|Λ|)
    let Cc := (c⁻¹)^(α-1/2) + Real.sqrt 2*(c⁻¹)^(1/2:ℝ)*N*(c⁻¹)^α
    let E0 := P3*K/2 + G^2*K^2
    let E1 := P3*K^2*G/2 + K*H3/2 + 2*K^3*G^3 + K^2*G*P3
    (∀ x ∈ S, |pd S aa (pd S bb (pullbackRhoT (fun p => Real.log (Ω p)))) x| ≤
      2*(2*(2*K)^2*Tc + κ*(2*G)) + 2*E0) ∧
    holderSemi (α-1/2) S (pd S aa (pd S bb (pullbackRhoT (fun p => Real.log (Ω p))))) ≤
      ENNReal.ofReal (2*(2*(2*K)*((2*K)*(Cc*Z2) + 16*G*Tc) + 2*(2*K)*(16*G)*Tc +
        (κ*(8*P3) + 8*Real.sqrt 2*K*Tc*(2*G))) + 4*E1) := by
  intro S Tc Z2 P3 H3 κ Cc E0 E1
  have hFS := fieldSecond_core (N := N) (u₁ := u₁) (ℓ := ℓ) (Ω := Ω) (r := r) (φ := φ)
    (fb := (cnTriple Ω r φ u₁ ℓ).2.1) (M1 := κ) (M2 := Tc) (N2 := Z2) hK hα hα1 hGdef hcdef hNc
    hΛ hdev hb hℓ hℓ1 hsub (hP3 := hP3)
  subst hGdef hcdef
  set G := |geometryBound K a (|Λ|)| with hGdef
  have hG : 0 ≤ G := abs_nonneg _
  set Q := centreTriangle u₁ (u₁+ℓ) with hQdef
  set T := rhoTDomain (cnNullDomain r u₁ ℓ) with hTdef
  set Ψ := coneGauge r u₁ ℓ with hΨdef
  set I := Icc u₁ (u₁+ℓ) with hIdef
  have hZr : 0 ≤ Z2 := ENNReal.toReal_nonneg
  have hP3r : 0 ≤ P3 := ENNReal.toReal_nonneg
  have hcb : u₁ < u₁+ℓ := by linarith
  have hQ := uniqueDiffOn_centreTriangle hcb
  have hQD : Q ⊆ D := fun p hp => (hsub hp).2.2.2
  have hs := hdev.2.2.2.2.2.1
  have hsQ := Model2.isDoubleNullSolution_mono hs hQD hQ
  have hcQ := C3Gauge.loc4Gauge_regularCentre_restrict hs (regularCentre_of_development hdev) hQD hQ
  obtain ⟨hgd,-,-,-,-,-,-,-,-⟩ := C3Gauge.loc4Gauge_transport hcb hsQ hcQ
  change IsIncrDiffeoOn 3 Ψ (Function.invFunOn Ψ I) I (Ψ '' I) at hgd
  obtain ⟨hΨc, -, hd1, hd2⟩ := ctxPersStep0_localGauge_jets hdev hb hcb hsub
  change ContDiffOn ℝ 3 Ψ I at hΨc
  change ∀ t ∈ I, derivWithin Ψ I t = 2*partialV D r (t,t) ∧
      2/K ≤ derivWithin Ψ I t ∧ derivWithin Ψ I t ≤ 2*K at hd1
  change ∀ t ∈ I, derivWithin (derivWithin Ψ I) I t = 2*partialV D (partialV D (r)) (t,t) ∧
      |derivWithin (derivWithin Ψ I) I t| ≤ 2*G at hd2
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_rhoTDomain hQ
  have hconv : Convex ℝ S := GC3.rhoTDomain_convex (convex_centreTriangle _ _)
  have hbox : Q ⊆ I ×ˢ I := fun p hp => ⟨⟨hp.1,hp.2.1.trans hp.2.2⟩,⟨hp.1.trans hp.2.1,hp.2.2⟩⟩
  obtain ⟨hcoord, hρ, hmap⟩ := GC3.setting_facts (G := Ψ) (D := cnNullDomain r u₁ ℓ) hbox rfl
    (fun p hp => hp.2.1)
  obtain ⟨hlen, htri, -, hclass⟩ := ctxGc_normalizedClass hΛ hdev hℓ hsub
  have hE : T = deltaJ u₁ (cnConeLength r u₁ ℓ) := by
    rw [hTdef, htri]
    exact C3Gauge.loc4Gauge_deltaJ _ _
  have hT : UniqueDiffOn ℝ T := by rw [hE]; exact uniqueDiffOn_deltaJ u₁ hlen
  have hTconv : Convex ℝ T := by rw [hE]; exact convex_deltaJ _ _
  have hΨ1 : DifferentiableOn ℝ Ψ I := hΨc.differentiableOn (by norm_num)
  have hΨ1d : ∀ t ∈ I, HasDerivWithinAt (derivWithin Ψ I) (derivWithin (derivWithin Ψ I) I t) I t := by
    intro t ht
    have hh := jet_hasDeriv hcb hΨc (j := 1) (by norm_num) ht
    simpa only [iteratedDerivWithin_one, iteratedDerivWithin_succ, iteratedDerivWithin_zero] using hh
  have hiter2 : iteratedDerivWithin 2 Ψ I = derivWithin (derivWithin Ψ I) I := by
    funext t; rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have hΨ2d : ∀ t ∈ I, HasDerivWithinAt (derivWithin (derivWithin Ψ I) I)
      (iteratedDerivWithin 3 Ψ I t) I t := by
    intro t ht
    have hh := jet_hasDeriv hcb hΨc (j := 2) (by norm_num) ht
    rwa [hiter2] at hh
  -- geometric facts
  have hρ1 : ∀ x ∈ S, x.1 ≤ 1 := by
    intro x hx
    have h1 := hcoord x hx
    linarith [h1.1.1, h1.2.2]
  have hdiam : ∀ x ∈ S, ∀ y ∈ S, zDist x y ≤ 2 := by
    intro x hx y hy
    have hx1 := hcoord x hx
    have hy1 := hcoord y hy
    have h1 : (x.1 - y.1)^2 ≤ 1 := by
      have : |x.1 - y.1| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hx1.1.1, hx1.1.2, hx1.2.1, hx1.2.2, hy1.1.1,
          hy1.1.2, hy1.2.1, hy1.2.2]
      nlinarith [abs_nonneg (x.1 - y.1), sq_abs (x.1 - y.1)]
    have h2 : (x.2 - y.2)^2 ≤ 1 := by
      have : |x.2 - y.2| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hx1.1.1, hx1.1.2, hx1.2.1, hx1.2.2, hy1.1.1,
          hy1.1.2, hy1.2.1, hy1.2.2]
      nlinarith [abs_nonneg (x.2 - y.2), sq_abs (x.2 - y.2)]
    unfold zDist
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlines : ∀ x y : ℝ × ℝ, |x.2 + x.1 - (y.2 + y.1)| ≤ 2 * zDist x y ∧
      |x.2 - x.1 - (y.2 - y.1)| ≤ 2 * zDist x y := by
    intro x y
    have hxy := abs_sub_le_zDist x y
    constructor
    · rw [show x.2 + x.1 - (y.2 + y.1) = (x.2 - y.2) + (x.1 - y.1) by ring]
      linarith [abs_add_le (x.2 - y.2) (x.1 - y.1)]
    · rw [show x.2 - x.1 - (y.2 - y.1) = (x.2 - y.2) - (x.1 - y.1) by ring]
      linarith [abs_sub (x.2 - y.2) (x.1 - y.1)]
  -- coefficient bounds
  have hlipΨ : ∀ x ∈ I, ∀ y ∈ I, |derivWithin Ψ I x - derivWithin Ψ I y| ≤ 2*G*|x-y| :=
    fun x hx y hy => lipschitz_of_deriv_bound hΨ1d (fun t ht => (hd2 t ht).2) hx hy
  have hlipΨ2 : ∀ x ∈ I, ∀ y ∈ I, |derivWithin (derivWithin Ψ I) I x -
      derivWithin (derivWithin Ψ I) I y| ≤ P3*|x-y| :=
    fun x hx y hy => lipschitz_of_deriv_bound hΨ2d (fun t ht => abs_le_of_supNorm1 hP3 ht) hx hy

  have hH3r : 0 ≤ H3 := ENNReal.toReal_nonneg
  set ωb := (cnTriple Ω r φ u₁ ℓ).2.1 with hωbdef
  have hωbC : ContDiffOn ℝ 2 ωb T := by rw [hE]; exact hclass.2.1
  have hωb : DifferentiableOn ℝ ωb T := hωbC.differentiableOn (by norm_num)
  have hωb1 : ∀ j : Bool, DifferentiableOn ℝ (pd T j ωb) T := fun j =>
    (GC3.pd_contDiffOn hT hωbC j).differentiableOn (by norm_num)
  have hkap := ctxGc_normalizedKappa ha hdev hb hℓ hsub
  have hκ0 : 0 ≤ κ := le_trans zero_le_one hkap.1
  have hTc2 : fieldOrderNorm 2 T ωb ≤ Tc := by
    have h1 := fieldOrderNorm_nonneg 3 T (cnTriple Ω r φ u₁ ℓ).1
    have h3 := fieldOrderNorm_nonneg 2 T (cnTriple Ω r φ u₁ ℓ).2.2
    change fieldOrderNorm 2 T ωb ≤ Loc4Tame157.topTripleNorm 2 T (cnTriple Ω r φ u₁ ℓ)
    unfold Loc4Tame157.topTripleNorm
    linarith
  have hTc0 : 0 ≤ Tc := (fieldOrderNorm_nonneg 2 T ωb).trans hTc2
  have hω2 : ∀ i j : Bool, ∀ z ∈ T, |pd T i (pd T j ωb) z| ≤ Tc := by
    intro i j z hz
    have hz' : z ∈ deltaJ u₁ (cnConeLength r u₁ ℓ) := hE ▸ hz
    have h := second_pd_le_orderNorm hlen (hE ▸ hωbC) i j hz'
    rw [← hE] at h
    exact h.trans hTc2
  have hω1 : ∀ j : Bool, ∀ z ∈ T, |pd T j ωb z| ≤ κ := fun j z hz => hkap.2.2.2.2.2.2.1 j z hz
  have hzT : ∀ i j : Bool, zSemi α T (pd T i (pd T j ωb)) ≤ ENNReal.ofReal Z2 := by
    intro i j
    have hw := Znorm186.word_zSemi_le_zTop T α [j, i] ωb
    have hfl : Flat.flatWordDerivative T [j, i] ωb = pd T i (pd T j ωb) := by
      cases i <;> cases j <;> rfl
    rw [hfl] at hw
    have h1 : ReadyD179.zTop [j, i].length α T ωb ≤ zTwoCn α Ω r φ u₁ ℓ := by
      unfold zTwoCn CtxSmall.levelTwoSize
      rw [← Znorm186.weightedSize_eq_zTop] at *
      exact le_add_self.trans le_self_add
    have e : ENNReal.ofReal Z2 = zTwoCn α Ω r φ u₁ ℓ := ENNReal.ofReal_toReal hZ
    rw [e]
    exact hw.trans h1
  have hFS' := hFS hκ0 hTc0 hZr hωbC hω1 hω2 hzT aa bb
  dsimp only at hFS'
  obtain ⟨hF1, hF2⟩ := hFS'
  -- the lapse law
  have hΩpos : ∀ p ∈ Q, 0 < Ω p := fun p hp => hs.2.2.2.2.2.1 _ (hQD hp)
  have hΨpos : ∀ t ∈ I, 0 < derivWithin Ψ I t :=
    fun t ht => (by positivity : (0:ℝ) < 2/K).trans_le (hd1 t ht).2.1
  have hΩLaw : ∀ p ∈ Q, cnLapseSquared Ω r u₁ ℓ (Ψ p.1, Ψ p.2) =
      Ω p / (derivWithin Ψ I p.1 * derivWithin Ψ I p.2) := by
    intro p hp
    change Ω (Function.invFunOn Ψ I (Ψ p.1), Function.invFunOn Ψ I (Ψ p.2)) /
      (derivWithin Ψ I (Function.invFunOn Ψ I (Ψ p.1)) *
        derivWithin Ψ I (Function.invFunOn Ψ I (Ψ p.2))) = _
    rw [hgd.leftInvOn (hbox hp).1, hgd.leftInvOn (hbox hp).2]
  have hΩbpos : ∀ p ∈ Q, 0 < cnLapseSquared Ω r u₁ ℓ (Ψ p.1, Ψ p.2) := by
    intro p hp
    rw [hΩLaw p hp]
    exact div_pos (hΩpos p hp) (mul_pos (hΨpos _ (hbox hp).1) (hΨpos _ (hbox hp).2))
  have hlaw : EqOn (pullbackRhoT (fun p => Real.log (Ω p)))
      (fun q => (ωb ∘ diagonalGaugeRhoT Ψ) q +
        (Real.log (derivWithin Ψ I (q.2 - q.1)) + Real.log (derivWithin Ψ I (q.2 + q.1)))) S := by
    intro q hq
    exact Cext206.Gauge3.ctxGc_logOmega2_pullback hgd hbox hΩLaw hΩbpos hq
  -- differentiability
  have hlP : DifferentiableOn ℝ (fun q : ℝ × ℝ => q.2 + q.1) S :=
    (((contDiff_snd.add contDiff_fst : ContDiff ℝ 1 (fun q : ℝ × ℝ => q.2 + q.1))).differentiable
      (by norm_num)).differentiableOn
  have hlM : DifferentiableOn ℝ (fun q : ℝ × ℝ => q.2 - q.1) S :=
    (((contDiff_snd.sub contDiff_fst : ContDiff ℝ 1 (fun q : ℝ × ℝ => q.2 - q.1))).differentiable
      (by norm_num)).differentiableOn
  have hmP : MapsTo (fun q : ℝ × ℝ => q.2 + q.1) S I := fun q hq => (hcoord q hq).2
  have hmM : MapsTo (fun q : ℝ × ℝ => q.2 - q.1) S I := fun q hq => (hcoord q hq).1
  have hp1d : DifferentiableOn ℝ (derivWithin Ψ I) I := fun t ht => (hΨ1d t ht).differentiableWithinAt
  have hlogd : DifferentiableOn ℝ (fun t => Real.log (derivWithin Ψ I t)) I :=
    hp1d.log (fun t ht => (hΨpos t ht).ne')
  have hdLv : DifferentiableOn ℝ (fun q : ℝ × ℝ => Real.log (derivWithin Ψ I (q.2 + q.1))) S :=
    hlogd.comp hlP hmP
  have hdLu : DifferentiableOn ℝ (fun q : ℝ × ℝ => Real.log (derivWithin Ψ I (q.2 - q.1))) S :=
    hlogd.comp hlM hmM
  have hdΦ : DifferentiableOn ℝ (diagonalGaugeRhoT Ψ) S := by
    have hP : DifferentiableOn ℝ (fun q : ℝ × ℝ => Ψ (q.2 + q.1)) S := hΨ1.comp hlP hmP
    have hM : DifferentiableOn ℝ (fun q : ℝ × ℝ => Ψ (q.2 - q.1)) S := hΨ1.comp hlM hmM
    have h1 : DifferentiableOn ℝ (fun q : ℝ × ℝ => (Ψ (q.2 + q.1) - Ψ (q.2 - q.1)) / 2) S := by
      simpa only [div_eq_mul_inv, Pi.sub_apply, Pi.add_apply] using (hP.sub hM).mul_const (2:ℝ)⁻¹
    have h2 : DifferentiableOn ℝ (fun q : ℝ × ℝ => (Ψ (q.2 + q.1) + Ψ (q.2 - q.1)) / 2) S := by
      simpa only [div_eq_mul_inv, Pi.sub_apply, Pi.add_apply] using (hP.add hM).mul_const (2:ℝ)⁻¹
    exact h1.prodMk h2
  have hdω : DifferentiableOn ℝ (ωb ∘ diagonalGaugeRhoT Ψ) S := hωb.comp hdΦ hmap
  -- the gauge factor e = Ψ″/Ψ′ and its derivative
  set e : ℝ → ℝ := fun t => derivWithin (derivWithin Ψ I) I t / derivWithin Ψ I t with hedef
  set e' : ℝ → ℝ := fun t => (iteratedDerivWithin 3 Ψ I t * derivWithin Ψ I t -
    derivWithin (derivWithin Ψ I) I t * derivWithin (derivWithin Ψ I) I t) / (derivWithin Ψ I t)^2
    with he'def
  have he : ∀ t ∈ I, HasDerivWithinAt e (e' t) I t := fun t ht =>
    (hΨ2d t ht).div (hΨ1d t ht) (hΨpos t ht).ne'
  have hed : DifferentiableOn ℝ e I := fun t ht => (he t ht).differentiableWithinAt
  set τ : ℝ := if bb then -1 else 1 with hτdef
  have hτ1 : |τ| = 1 := by rw [hτdef]; split_ifs <;> simp
  -- first derivative
  obtain ⟨hpv, hpu⟩ := pd_log_lines hS hΨ1d hΨpos hcoord bb
  have hfirst : EqOn (pd S bb (pullbackRhoT (fun p => Real.log (Ω p))))
      (fun q => pd S bb (ωb ∘ diagonalGaugeRhoT Ψ) q + (τ * e (q.2 - q.1) + e (q.2 + q.1))) S := by
    intro q hq
    have h1 := GC3.pd_congr hlaw bb hq
    have h2 := GC3.pd_add hS hdω (hdLu.add hdLv) bb hq
    have h3 := GC3.pd_add hS hdLu hdLv bb hq
    simp only [Pi.add_apply] at h2 h3
    rw [h1]
    change pd S bb ((ωb ∘ diagonalGaugeRhoT Ψ) +
      ((fun q => Real.log (derivWithin Ψ I (q.2 - q.1))) +
        (fun q => Real.log (derivWithin Ψ I (q.2 + q.1))))) q = _
    rw [h2]
    change pd S bb (ωb ∘ diagonalGaugeRhoT Ψ) q +
      pd S bb ((fun q => Real.log (derivWithin Ψ I (q.2 - q.1))) +
        (fun q => Real.log (derivWithin Ψ I (q.2 + q.1)))) q = _
    rw [h3, hpv hq, hpu hq]
  -- second derivative
  have hFd : DifferentiableOn ℝ (pd S bb (ωb ∘ diagonalGaugeRhoT Ψ)) S := by
    have hch := diagonal_pd_comp hS hΨ1 hcoord hmap hωb bb
    refine DifferentiableOn.congr ?_ hch
    have hP : DifferentiableOn ℝ (fun q : ℝ × ℝ => derivWithin Ψ I (q.2 + q.1)) S :=
      hp1d.comp hlP hmP
    have hM : DifferentiableOn ℝ (fun q : ℝ × ℝ => derivWithin Ψ I (q.2 - q.1)) S :=
      hp1d.comp hlM hmM
    have hg1 : DifferentiableOn ℝ (pd T true ωb ∘ diagonalGaugeRhoT Ψ) S := (hωb1 true).comp hdΦ hmap
    have hg2 : DifferentiableOn ℝ (pd T false ωb ∘ diagonalGaugeRhoT Ψ) S :=
      (hωb1 false).comp hdΦ hmap
    have k1 := (((hP.add (hM.const_mul (if bb then 1 else -1))).mul_const (2:ℝ)⁻¹).mul hg1)
    have k2 := (((hP.sub (hM.const_mul (if bb then 1 else -1))).mul_const (2:ℝ)⁻¹).mul hg2)
    have k := k1.add k2
    refine k.congr ?_
    intro q hq
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.comp_apply, div_eq_mul_inv]
    rfl
  have hdeu : DifferentiableOn ℝ (fun q : ℝ × ℝ => τ * e (q.2 - q.1)) S :=
    (hed.comp hlM hmM).const_mul τ
  have hdev' : DifferentiableOn ℝ (fun q : ℝ × ℝ => e (q.2 + q.1)) S := hed.comp hlP hmP
  have hLu := (pd_lines hS (h := fun t => τ * e t) (h' := fun t => τ * e' t)
    (fun t ht => (he t ht).const_mul τ) hcoord aa).2
  have hLv := (pd_lines hS he hcoord aa).1
  have hform : EqOn (pd S aa (pd S bb (pullbackRhoT (fun p => Real.log (Ω p)))))
      (fun q => pd S aa (pd S bb (ωb ∘ diagonalGaugeRhoT Ψ)) q +
        ((if aa then -1 else 1) * (τ * e' (q.2 - q.1)) + e' (q.2 + q.1))) S := by
    intro q hq
    rw [GC3.pd_congr hfirst aa hq]
    have h2 := GC3.pd_add hS hFd (hdeu.add hdev') aa hq
    have h3 := GC3.pd_add hS hdeu hdev' aa hq
    simp only [Pi.add_apply] at h2 h3
    change pd S aa ((pd S bb (ωb ∘ diagonalGaugeRhoT Ψ)) +
      ((fun q => τ * e (q.2 - q.1)) + (fun q => e (q.2 + q.1)))) q = _
    rw [h2]
    change pd S aa (pd S bb (ωb ∘ diagonalGaugeRhoT Ψ)) q +
      pd S aa ((fun q => τ * e (q.2 - q.1)) + (fun q => e (q.2 + q.1))) q = _
    rw [h3, hLu hq, hLv hq]
  -- the one-dimensional gauge bounds
  have hI1 : ∀ x ∈ I, ∀ y ∈ I, |x - y| ≤ 1 := by
    intro x hx y hy
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

  have hβ0 : 0 ≤ α - 1/2 := by linarith
  have hβ1 : α - 1/2 ≤ 1 := by linarith
  obtain ⟨hE0, hE1⟩ := logDerivTwo_bounds (p1 := derivWithin Ψ I)
    (p2 := derivWithin (derivWithin Ψ I) I) (p3 := iteratedDerivWithin 3 Ψ I) (I := I)
    (P3 := P3) (H3 := H3) hI1 hK hG hP3r hβ0 hβ1 (fun t ht => (hd1 t ht).2)
    (fun t ht => (hd2 t ht).2) (fun t ht => abs_le_of_supNorm1 hP3 ht) hlipΨ hlipΨ2
    (fun x hx y hy => abs_sub_le_holderSemi1 hH3 hx hy)
  have hE0' : ∀ t ∈ I, |e' t| ≤ E0 := hE0
  have hE1' : ∀ x ∈ I, ∀ y ∈ I, |e' x - e' y| ≤ E1 * |x - y|^(α-1/2) := hE1
  have hE00 : 0 ≤ E0 := (abs_nonneg _).trans (hE0' u₁ ⟨le_rfl, by linarith⟩)
  have hE10 : 0 ≤ E1 := by positivity
  have hσ : ∀ s : ℝ, |s| = 1 → ∀ x : ℝ, |s * x| = |x| := fun s hs x => by rw [abs_mul, hs, one_mul]
  have hsa : |(if aa then (-1:ℝ) else 1)| = 1 := by split_ifs <;> simp
  constructor
  · intro x hx
    rw [hform hx]
    have k1 := hF1 x hx
    have k2 := hE0' _ (hcoord x hx).1
    have k3 := hE0' _ (hcoord x hx).2
    have := abs_add_le (pd S aa (pd S bb (ωb ∘ diagonalGaugeRhoT Ψ)) x)
      ((if aa then -1 else 1) * (τ * e' (x.2 - x.1)) + e' (x.2 + x.1))
    have := abs_add_le ((if aa then -1 else 1) * (τ * e' (x.2 - x.1))) (e' (x.2 + x.1))
    rw [hσ _ hsa, hσ _ hτ1] at this
    linarith
  · rw [holderSemi_congr_on hform]
    refine (ReadyD179.holderSemi_add_le _ _).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add (le_self_add.trans hF2) ?_
    apply holderSemi_le_ofReal
    intro x hx y hy _
    have hpow : ∀ s : ℝ, |s| = 1 → |(x.2 + s*x.1) - (y.2 + s*y.1)| ^ (α-1/2) ≤
        2 * zDist x y ^ (α-1/2) := by
      intro s hs
      have hxy := abs_sub_le_zDist x y
      have h1 : |(x.2 + s*x.1) - (y.2 + s*y.1)| ≤ 2 * zDist x y := by
        rw [show (x.2 + s*x.1) - (y.2 + s*y.1) = (x.2 - y.2) + s*(x.1 - y.1) by ring]
        have := abs_add_le (x.2 - y.2) (s*(x.1 - y.1))
        rw [abs_mul, hs, one_mul] at this
        linarith
      calc |(x.2 + s*x.1) - (y.2 + s*y.1)| ^ (α-1/2) ≤ (2 * zDist x y) ^ (α-1/2) :=
            Real.rpow_le_rpow (abs_nonneg _) h1 hβ0
        _ = 2^(α-1/2) * zDist x y ^ (α-1/2) := Real.mul_rpow (by norm_num) (zDist_nonneg _ _)
        _ ≤ 2 * zDist x y ^ (α-1/2) := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (zDist_nonneg _ _) _)
            calc (2:ℝ)^(α-1/2) ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ1
              _ = 2 := Real.rpow_one 2
    have hv := hpow 1 (by norm_num)
    have hu := hpow (-1) (by norm_num)
    simp only [one_mul, neg_mul, ← sub_eq_add_neg] at hv hu
    have k1 := hE1' _ (hcoord x hx).2 _ (hcoord y hy).2
    have k2 := hE1' _ (hcoord x hx).1 _ (hcoord y hy).1
    have e1 : ((if aa then -1 else 1) * (τ * e' (x.2 - x.1)) + e' (x.2 + x.1)) -
        ((if aa then -1 else 1) * (τ * e' (y.2 - y.1)) + e' (y.2 + y.1)) =
        (if aa then -1 else 1) * (τ * (e' (x.2 - x.1) - e' (y.2 - y.1))) +
          (e' (x.2 + x.1) - e' (y.2 + y.1)) := by ring
    rw [e1]
    have := abs_add_le ((if aa then -1 else 1) * (τ * (e' (x.2 - x.1) - e' (y.2 - y.1))))
      (e' (x.2 + x.1) - e' (y.2 + y.1))
    rw [hσ _ hsa, hσ _ hτ1] at this
    have m1 := mul_le_mul_of_nonneg_left hv hE10
    have m2 := mul_le_mul_of_nonneg_left hu hE10
    nlinarith

end CriticalCollapse.Gc229
