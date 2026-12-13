module

public import CriticalCollapse.Proofs.Gc229.RadiusTwo

@[expose] public section

/-!
# CTX-GC(b), second bullet: the radius summands `|∂³r|`, `[∂³r]_β` of `top₂`

Source: L.688, L.698-701: `r = r̄∘(Ψ×Ψ)`; the top-order gauge term
is `r̄_v̄Ψ‴` (step 4). With `∂_b(r̄∘Φ) = coef(σ_b)g_ρ + coef(−σ_b)g_t`, `g_j = (∂_jr̄)∘Φ`,
`∂_c∂_a(coef·g) = coef·∂_c∂_ag + ∂_ag·dcoef_c + g·ddcoef + dcoef_a·∂_cg`, where `ddcoef` carries
`Ψ‴`. `∂_c∂_ag` is `Gc229.fieldSecond_core` for `f̄ = ∂_jr̄`.
-/

namespace CriticalCollapse.Gc229

open Set ZClass CtxGs187 Ctx202 CtxSmall3 CentreExt CextO2 BdBondi Loc4 Loc4b DoubleNull Gc217
  Gc226
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-GC(b), radius third-order step on one
triangle: in the §2.7 setting (development, `Λ < 0`, `0 ≤ a`, (K) on the region), for a centre
triangle `Δ(u₁,u₁+ℓ)`, `0 < ℓ ≤ 1`, in the region, with finite `Z₂^cn`, `sup|Ψ‴|` and `[Ψ‴]_β`,
every third `(ρ,t)` partial of the model radius satisfies `|∂_c∂_a∂_br| ≤ R₀` and
`[∂_c∂_a∂_br]_β ≤ R₁`, with `R₀, R₁` the explicit polynomials below in `K, G, κ, C_c, T^cn,
Z₂^cn, sup|Ψ‴|, [Ψ‴]_β`. -/
theorem radiusThird_core {Λ R a K u₁ ℓ α G c : ℝ} {N : ℕ} {d : ℝ → ℝ}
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
    (cc aa bb : Bool) :
    let S := rhoTDomain (centreTriangle u₁ (u₁+ℓ))
    let Tc := topCn Ω r φ u₁ ℓ
    let Z2 := (zTwoCn α Ω r φ u₁ ℓ).toReal
    let P3 := (supNorm1 (Icc u₁ (u₁+ℓ))
      (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)))).toReal
    let H3 := (holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
      (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)))).toReal
    let κ := kappaWitness K G (|Λ|)
    let Cc := (c⁻¹)^(α-1/2) + Real.sqrt 2*(c⁻¹)^(1/2:ℝ)*N*(c⁻¹)^α
    let W0 := 2*(2*(2*K)^2*Tc + κ*(2*G))
    let W1 := 2*(2*(2*K)*((2*K)*(Cc*Z2) + 16*G*Tc) + 2*(2*K)*(16*G)*Tc +
        (κ*(8*P3) + 8*Real.sqrt 2*K*Tc*(2*G)))
    let D0 := 2*((2*K)*κ)
    let D1 := 2*((2*K)*(8*Real.sqrt 2*K*Tc) + 16*G*κ)
    (∀ x ∈ S, |pd S cc (pd S aa (pd S bb (pullbackRhoT r))) x| ≤
      2*(2*K*W0 + D0*(2*G) + (κ*P3 + 2*G*D0))) ∧
    holderSemi (α-1/2) S (pd S cc (pd S aa (pd S bb (pullbackRhoT r)))) ≤
      ENNReal.ofReal (2*((2*K*W1 + W0*(16*G)) + (D0*(8*P3) + 2*G*D1) +
        ((κ*(2*H3) + P3*(8*Real.sqrt 2*K*κ)) + (2*G*D1 + D0*(8*P3))))) := by
  intro S Tc Z2 P3 H3 κ Cc W0 W1 D0 D1
  have R1 := radiusFirst_facts (u₁ := u₁) (ℓ := ℓ) (Ω := Ω) (r := r) (φ := φ) hK ha hα hα1 hGdef
    hΛ hdev hb hℓ hℓ1 hsub
  have R2 := radiusSecond_facts (N := N) (u₁ := u₁) (ℓ := ℓ) (Ω := Ω) (r := r) (φ := φ) hK ha hα
    hα1 hGdef hcdef hNc hΛ hdev hb hℓ hℓ1 hsub hZ hP3
  dsimp only at R1 R2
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
  have hcoefSup : ∀ s : ℝ, |s| = 1 → ∀ x ∈ S,
      |(derivWithin Ψ I (x.2 + x.1) + s * derivWithin Ψ I (x.2 - x.1)) / 2| ≤ 2*K := by
    intro s hs x hx
    have h1 := (hd1 _ (hcoord x hx).2).2
    have h2 := (hd1 _ (hcoord x hx).1).2
    rw [abs_div, abs_two, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    have h3 := abs_add_le (derivWithin Ψ I (x.2 + x.1)) (s * derivWithin Ψ I (x.2 - x.1))
    rw [abs_mul, hs, one_mul] at h3
    have h4 : |derivWithin Ψ I (x.2 + x.1)| ≤ 2*K := by
      rw [abs_of_pos ((by positivity : (0:ℝ) < 2/K).trans_le h1.1)]; exact h1.2
    have h5 : |derivWithin Ψ I (x.2 - x.1)| ≤ 2*K := by
      rw [abs_of_pos ((by positivity : (0:ℝ) < 2/K).trans_le h2.1)]; exact h2.2
    linarith
  have hcoefZ : ∀ s : ℝ, |s| = 1 → zSemi α S (fun x =>
      (derivWithin Ψ I (x.2 + x.1) + s * derivWithin Ψ I (x.2 - x.1)) / 2) ≤
        ENNReal.ofReal (16*G) := by
    intro s hs
    have h := zSemi_le_of_lipschitz hα.le hα1.le (by positivity : (0:ℝ) ≤ 4*G) hρ1 hdiam
      (f := fun x => (derivWithin Ψ I (x.2 + x.1) + s * derivWithin Ψ I (x.2 - x.1)) / 2)
      (fun x hx y hy => by
        have hv := hlipΨ _ (hcoord x hx).2 _ (hcoord y hy).2
        have hu := hlipΨ _ (hcoord x hx).1 _ (hcoord y hy).1
        obtain ⟨hdv, hdu⟩ := hlines x y
        have e : (derivWithin Ψ I (x.2 + x.1) + s * derivWithin Ψ I (x.2 - x.1)) / 2 -
            (derivWithin Ψ I (y.2 + y.1) + s * derivWithin Ψ I (y.2 - y.1)) / 2 =
            ((derivWithin Ψ I (x.2 + x.1) - derivWithin Ψ I (y.2 + y.1)) +
              s * (derivWithin Ψ I (x.2 - x.1) - derivWithin Ψ I (y.2 - y.1))) / 2 := by ring
        rw [e, abs_div, abs_two]
        have h3 := abs_add_le (derivWithin Ψ I (x.2 + x.1) - derivWithin Ψ I (y.2 + y.1))
          (s * (derivWithin Ψ I (x.2 - x.1) - derivWithin Ψ I (y.2 - y.1)))
        rw [abs_mul, hs, one_mul] at h3
        have h4 : 2*G*|x.2 + x.1 - (y.2 + y.1)| ≤ 2*G*(2*zDist x y) :=
          mul_le_mul_of_nonneg_left hdv (by positivity)
        have h5 : 2*G*|x.2 - x.1 - (y.2 - y.1)| ≤ 2*G*(2*zDist x y) :=
          mul_le_mul_of_nonneg_left hdu (by positivity)
        rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
        linarith)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hdcoefSup : ∀ s : ℝ, |s| = 1 → ∀ b : Bool, ∀ x ∈ S,
      |(derivWithin (derivWithin Ψ I) I (x.2 + x.1) +
        s * ((if b then -1 else 1) * derivWithin (derivWithin Ψ I) I (x.2 - x.1))) / 2| ≤ 2*G := by
    intro s hs b x hx
    rw [abs_div, abs_two, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    have h3 := abs_add_le (derivWithin (derivWithin Ψ I) I (x.2 + x.1))
      (s * ((if b then -1 else 1) * derivWithin (derivWithin Ψ I) I (x.2 - x.1)))
    have hb1 : |(if b then (-1:ℝ) else 1)| = 1 := by cases b <;> simp
    rw [abs_mul, abs_mul, hs, hb1, one_mul, one_mul] at h3
    have h4 := (hd2 _ (hcoord x hx).2).2
    have h5 := (hd2 _ (hcoord x hx).1).2
    linarith
  have hdcoefZ : ∀ s : ℝ, |s| = 1 → ∀ b : Bool, zSemi α S (fun x =>
      (derivWithin (derivWithin Ψ I) I (x.2 + x.1) +
        s * ((if b then -1 else 1) * derivWithin (derivWithin Ψ I) I (x.2 - x.1))) / 2) ≤
        ENNReal.ofReal (8*P3) := by
    intro s hs b
    have hb1 : |(if b then (-1:ℝ) else 1)| = 1 := by cases b <;> simp
    have h := zSemi_le_of_lipschitz hα.le hα1.le (by positivity : (0:ℝ) ≤ 2*P3) hρ1 hdiam
      (f := fun x => (derivWithin (derivWithin Ψ I) I (x.2 + x.1) +
        s * ((if b then -1 else 1) * derivWithin (derivWithin Ψ I) I (x.2 - x.1))) / 2)
      (fun x hx y hy => by
        have hv := hlipΨ2 _ (hcoord x hx).2 _ (hcoord y hy).2
        have hu := hlipΨ2 _ (hcoord x hx).1 _ (hcoord y hy).1
        obtain ⟨hdv, hdu⟩ := hlines x y
        have e : (derivWithin (derivWithin Ψ I) I (x.2 + x.1) +
            s * ((if b then -1 else 1) * derivWithin (derivWithin Ψ I) I (x.2 - x.1))) / 2 -
            (derivWithin (derivWithin Ψ I) I (y.2 + y.1) +
            s * ((if b then -1 else 1) * derivWithin (derivWithin Ψ I) I (y.2 - y.1))) / 2 =
            ((derivWithin (derivWithin Ψ I) I (x.2 + x.1) - derivWithin (derivWithin Ψ I) I (y.2 + y.1)) +
              s * ((if b then -1 else 1) * (derivWithin (derivWithin Ψ I) I (x.2 - x.1) -
                derivWithin (derivWithin Ψ I) I (y.2 - y.1)))) / 2 := by ring
        rw [e, abs_div, abs_two]
        have h3 := abs_add_le
          (derivWithin (derivWithin Ψ I) I (x.2 + x.1) - derivWithin (derivWithin Ψ I) I (y.2 + y.1))
          (s * ((if b then -1 else 1) * (derivWithin (derivWithin Ψ I) I (x.2 - x.1) -
                derivWithin (derivWithin Ψ I) I (y.2 - y.1))))
        rw [abs_mul, abs_mul, hs, hb1, one_mul, one_mul] at h3
        have h4 : P3*|x.2 + x.1 - (y.2 + y.1)| ≤ P3*(2*zDist x y) :=
          mul_le_mul_of_nonneg_left hdv hP3r
        have h5 : P3*|x.2 - x.1 - (y.2 - y.1)| ≤ P3*(2*zDist x y) :=
          mul_le_mul_of_nonneg_left hdu hP3r
        rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
        linarith)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hCc0 : 0 ≤ Cc := by positivity
  have hH3r : 0 ≤ H3 := ENNReal.toReal_nonneg
  have hβ0 : 0 ≤ α - 1/2 := by linarith
  have hβ1 : α - 1/2 ≤ 1 := by linarith
  set rb := (cnTriple Ω r φ u₁ ℓ).1 with hrbdef
  have hrbC : ContDiffOn ℝ 3 rb T := by rw [hE]; exact hclass.1
  have hrb : DifferentiableOn ℝ rb T := hrbC.differentiableOn (by norm_num)
  have hrb1C : ∀ j : Bool, ContDiffOn ℝ 2 (pd T j rb) T := fun j => GC3.pd_contDiffOn hT hrbC j
  have hrb1 : ∀ j : Bool, DifferentiableOn ℝ (pd T j rb) T := fun j =>
    (hrb1C j).differentiableOn (by norm_num)
  have hrb2 : ∀ i j : Bool, DifferentiableOn ℝ (pd T i (pd T j rb)) T := fun i j =>
    (GC3.pd_contDiffOn hT (hrb1C j) i).differentiableOn (by norm_num)
  have hkap := ctxGc_normalizedKappa ha hdev hb hℓ hsub
  have hκ0 : 0 ≤ κ := le_trans zero_le_one hkap.1
  have hTc3 : fieldOrderNorm 3 T rb ≤ Tc := by
    have h2 := fieldOrderNorm_nonneg 2 T (cnTriple Ω r φ u₁ ℓ).2.1
    have h3 := fieldOrderNorm_nonneg 2 T (cnTriple Ω r φ u₁ ℓ).2.2
    change fieldOrderNorm 3 T rb ≤ Loc4Tame157.topTripleNorm 2 T (cnTriple Ω r φ u₁ ℓ)
    unfold Loc4Tame157.topTripleNorm
    linarith
  have hTc0 : 0 ≤ Tc := (fieldOrderNorm_nonneg 3 T rb).trans hTc3
  -- the radius law and the first-order formula
  have hlaw : EqOn (pullbackRhoT r) (rb ∘ diagonalGaugeRhoT Ψ) S := by
    intro q hq
    exact c3xGC_pullback_field (f := cnField r u₁ ℓ r)
      (fun p hp => ctxGc_field_chain hgd.strictMonoOn.injOn hp) hq
  obtain ⟨hg1, hP2, hform0⟩ := diagonal_pd3_comp hS hΨ1 hΨ1d hΨ2d hcoord hmap hrb hrb1 hrb2 cc aa bb
  let coef : ℝ → ℝ × ℝ → ℝ := fun s q => (derivWithin Ψ I (q.2 + q.1) + s * derivWithin Ψ I (q.2 - q.1)) / 2
  let dcoef : ℝ → Bool → ℝ × ℝ → ℝ := fun s b q =>
    (derivWithin (derivWithin Ψ I) I (q.2 + q.1) +
      s * ((if b then -1 else 1) * derivWithin (derivWithin Ψ I) I (q.2 - q.1))) / 2
  let ddcoef : ℝ → Bool → Bool → ℝ × ℝ → ℝ := fun s b b' q =>
    (iteratedDerivWithin 3 Ψ I (q.2 + q.1) +
      (s * (if b then -1 else 1)) * ((if b' then -1 else 1) * iteratedDerivWithin 3 Ψ I (q.2 - q.1))) / 2
  let g : Bool → ℝ × ℝ → ℝ := fun j => pd T j rb ∘ diagonalGaugeRhoT Ψ
  have hform : EqOn (pd S cc (pd S aa (pd S bb (pullbackRhoT r))))
      (fun q => pd S cc (pd S aa (fun q => coef (if bb then 1 else -1) q * g true q)) q +
        pd S cc (pd S aa (fun q => coef (-(if bb then 1 else -1)) q * g false q)) q) S := by
    intro q hq
    rw [GC3.pd_congr (GC3.pd_congr (GC3.pd_congr hlaw bb) aa) cc hq]
    exact hform0 hq
  -- the factor bounds
  have hσ1 : ∀ b : Bool, |(if b then (1:ℝ) else -1)| = 1 := fun b => by cases b <;> simp
  have hσm : ∀ b : Bool, |-(if b then (1:ℝ) else -1)| = 1 := fun b => by rw [abs_neg]; exact hσ1 b
  obtain ⟨hg0, hgH, hDg⟩ := R1
  have hSec := R2
  have hdc0 : ∀ s : ℝ, |s| = 1 → ∀ b, ∀ x ∈ S, |dcoef s b x| ≤ 2*G := fun s hs b x hx =>
    hdcoefSup s hs b x hx
  have hdcH : ∀ s : ℝ, |s| = 1 → ∀ b, holderSemi (α-1/2) S (dcoef s b) ≤ ENNReal.ofReal (8*P3) :=
    fun s hs b => holder_le_of_zSemi (hdcoefZ s hs b)
  have hddb : ∀ s : ℝ, |s| = 1 → ∀ b b',
      (∀ x ∈ S, |ddcoef s b b' x| ≤ P3) ∧
      holderSemi (α-1/2) S (ddcoef s b b') ≤ ENNReal.ofReal (2*H3) := fun s hs b b' =>
    ddcoef_bounds hβ0 hβ1 hH3r hs b b' hcoord (fun t ht => abs_le_of_supNorm1 hP3 ht)
      (fun x hx y hy => abs_sub_le_holderSemi1 hH3 hx hy)
  have hW0 : 0 ≤ W0 := by positivity
  have hW1 : 0 ≤ W1 := by positivity
  have hD0 : 0 ≤ D0 := by positivity
  have hD1 : 0 ≤ D1 := by positivity
  have h2K : (0:ℝ) ≤ 2*K := by positivity
  have h16G : (0:ℝ) ≤ 16*G := by positivity
  have h2G : (0:ℝ) ≤ 2*G := by positivity
  have h8P : (0:ℝ) ≤ 8*P3 := by positivity
  have h2H : (0:ℝ) ≤ 2*H3 := by positivity
  have hgk : (0:ℝ) ≤ 8*Real.sqrt 2*K*κ := by positivity
  have hSec2 : ∀ j : Bool, ∀ c' a' : Bool, (∀ x ∈ S, |pd S c' (pd S a' (g j)) x| ≤ W0) ∧
      zSemi α S (pd S c' (pd S a' (g j))) ≤ ENNReal.ofReal W1 := hSec
  have hDg2 : ∀ a' j, (∀ x ∈ S, |pd S a' (g j) x| ≤ D0) ∧
      holderSemi (α-1/2) S (pd S a' (g j)) ≤ ENNReal.ofReal D1 := hDg
  clear hSec hDg
  clear_value W0 W1 D0 D1
  -- one product `coef s · g j`
  have hone : ∀ s : ℝ, |s| = 1 → ∀ j,
      (∀ x ∈ S, |pd S cc (pd S aa (fun q => coef s q * g j q)) x| ≤
        2*K*W0 + D0*(2*G) + (κ*P3 + 2*G*D0)) ∧
      holderSemi (α-1/2) S (pd S cc (pd S aa (fun q => coef s q * g j q))) ≤
        ENNReal.ofReal ((2*K*W1 + W0*(16*G)) + (D0*(8*P3) + 2*G*D1) +
          ((κ*(2*H3) + P3*(8*Real.sqrt 2*K*κ)) + (2*G*D1 + D0*(8*P3)))) := by
    intro s hs j
    obtain ⟨hs0, hs1⟩ := hSec2 j cc aa
    obtain ⟨ha0, ha1⟩ := hDg2 aa j
    obtain ⟨hc0', hc1⟩ := hDg2 cc j
    obtain ⟨hd0, hd1'⟩ := hddb s hs aa cc
    exact third_piece_bound h2K h16G hW0 hW1 hD0 hD1 h2G h8P hκ0 hgk hP3r h2H (hP2 s j aa cc) (hcoefSup s hs) (holder_le_of_zSemi (hcoefZ s hs))
      hs0 (holder_le_of_zSemi hs1) ha0 ha1 hc0' hc1 (hdc0 s hs aa) (hdcH s hs aa)
      (hdc0 s hs cc) (hdcH s hs cc) (hg0 j) (hgH j) hd0 hd1'
  obtain ⟨u0, u1⟩ := hone _ (hσ1 bb) true
  obtain ⟨v0, v1⟩ := hone _ (hσm bb) false
  constructor
  · intro x hx
    rw [hform hx]
    have := abs_add_le (pd S cc (pd S aa (fun q => coef (if bb then 1 else -1) q * g true q)) x)
      (pd S cc (pd S aa (fun q => coef (-(if bb then 1 else -1)) q * g false q)) x)
    linarith [u0 x hx, v0 x hx]
  · rw [holderSemi_congr_on hform]
    have hX : 0 ≤ (2*K*W1 + W0*(16*G)) + (D0*(8*P3) + 2*G*D1) +
        ((κ*(2*H3) + P3*(8*Real.sqrt 2*K*κ)) + (2*G*D1 + D0*(8*P3))) := by positivity
    refine (hadd_bound hX hX u1 v1).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    ring

end CriticalCollapse.Gc229

