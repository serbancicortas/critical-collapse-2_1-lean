module

public import CriticalCollapse.Proofs.Gc229.RadiusCalc

@[expose] public section

/-!
# CTX-GC(b), second bullet: first-order composites of the barred radius

Source: L.698-701. For `g_j = (∂_jr̄)∘Φ`, `Φ = diagonalGaugeRhoT Ψ`:
`|g_j| ≤ κ`, `[g_j]_β ≤ 8√2Kκ` (Lipschitz, `|∂²r̄| ≤ κ`, step 0), and
`∂_a g_j = coef·(∂∂_jr̄)∘Φ + coef·(∂∂_jr̄)∘Φ` with sup `≤ 4Kκ` and `[·]_β ≤ 2(16√2K²T^cn + 16Gκ)`
(`|∂³r̄| ≤ T^cn`).
-/

namespace CriticalCollapse.Gc229

open Set ZClass CtxGs187 Ctx202 CtxSmall3 CentreExt CextO2 BdBondi Loc4 Loc4b DoubleNull Gc217
  Gc226
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-GC(b), first-order radius composites: in the §2.7
setting (development, `Λ < 0`, `0 ≤ a`, (K) on the region), for a centre triangle `Δ(u₁,u₁+ℓ)`,
`0 < ℓ ≤ 1`, in the region, `g_j = (∂_jr̄)∘(Ψ×Ψ)` satisfies `|g_j| ≤ κ`, `[g_j]_β ≤ 8√2Kκ`,
`|∂_ag_j| ≤ 4Kκ` and `[∂_ag_j]_β ≤ 2(16√2K²T^cn + 16Gκ)`. -/
theorem radiusFirst_facts {Λ R a K u₁ ℓ α G : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hK : 0 < K) (ha : 0 ≤ a) (hα : 1/2 < α) (hα1 : α < 1)
    (hGdef : G = |geometryBound K a (|Λ|)|)
    (hΛ : Λ < 0) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D) :
    let S := rhoTDomain (centreTriangle u₁ (u₁+ℓ))
    let Tc := topCn Ω r φ u₁ ℓ
    let κ := kappaWitness K G (|Λ|)
    (∀ j, ∀ x ∈ S, |(pd (rhoTDomain (cnNullDomain r u₁ ℓ)) j (cnTriple Ω r φ u₁ ℓ).1 ∘ diagonalGaugeRhoT (coneGauge r u₁ ℓ)) x| ≤ κ) ∧
    (∀ j, holderSemi (α-1/2) S (pd (rhoTDomain (cnNullDomain r u₁ ℓ)) j (cnTriple Ω r φ u₁ ℓ).1 ∘ diagonalGaugeRhoT (coneGauge r u₁ ℓ)) ≤ ENNReal.ofReal (8*Real.sqrt 2*K*κ)) ∧
    (∀ a' j, (∀ x ∈ S, |pd S a' (pd (rhoTDomain (cnNullDomain r u₁ ℓ)) j (cnTriple Ω r φ u₁ ℓ).1 ∘ diagonalGaugeRhoT (coneGauge r u₁ ℓ)) x| ≤ 2*((2*K)*κ)) ∧
      holderSemi (α-1/2) S (pd S a' (pd (rhoTDomain (cnNullDomain r u₁ ℓ)) j (cnTriple Ω r φ u₁ ℓ).1 ∘ diagonalGaugeRhoT (coneGauge r u₁ ℓ))) ≤
        ENNReal.ofReal (2*((2*K)*(8*Real.sqrt 2*K*Tc) + 16*G*κ))) := by
  intro S Tc κ
  subst hGdef
  set G := |geometryBound K a (|Λ|)| with hGdef
  have hG : 0 ≤ G := abs_nonneg _
  set Q := centreTriangle u₁ (u₁+ℓ) with hQdef
  set T := rhoTDomain (cnNullDomain r u₁ ℓ) with hTdef
  set Ψ := coneGauge r u₁ ℓ with hΨdef
  set I := Icc u₁ (u₁+ℓ) with hIdef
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
  have hlipΨ : ∀ x ∈ I, ∀ y ∈ I, |derivWithin Ψ I x - derivWithin Ψ I y| ≤ 2*G*|x-y| :=
    fun x hx y hy => lipschitz_of_deriv_bound hΨ1d (fun t ht => (hd2 t ht).2) hx hy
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
  have hΨlip : ∀ x ∈ I, ∀ y ∈ I, |Ψ x - Ψ y| ≤ 2*K*|x-y| := by
    have hD : ∀ t ∈ I, HasDerivWithinAt Ψ (derivWithin Ψ I t) I t := fun t ht =>
      (hΨ1 t ht).hasDerivWithinAt
    intro x hx y hy
    have hpos : 0 < derivWithin Ψ I x := (by positivity : (0:ℝ) < 2/K).trans_le (hd1 x hx).2.1
    exact lipschitz_of_deriv_bound hD (fun t ht => by
      rw [abs_of_pos ((by positivity : (0:ℝ) < 2/K).trans_le (hd1 t ht).2.1)]
      exact (hd1 t ht).2.2) hx hy
  have hΦlip : ∀ x ∈ S, ∀ y ∈ S,
      zDist (diagonalGaugeRhoT Ψ x) (diagonalGaugeRhoT Ψ y) ≤ 2*K * zDist x y :=
    fun x hx y hy => c3xGC_diagonalGaugeRhoT_lipschitz (by positivity) hΨlip (hcoord x hx)
      (hcoord y hy)
  set rb := (cnTriple Ω r φ u₁ ℓ).1 with hrbdef
  have hrbC : ContDiffOn ℝ 3 rb T := by rw [hE]; exact hclass.1
  have hTc : IsCompact T := by rw [hE]; exact isCompact_deltaJ _ _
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
  have hr1 : ∀ j : Bool, ∀ z ∈ T, |pd T j rb z| ≤ κ := fun j z hz => hkap.2.2.2.2.1 j z hz
  have hr2 : ∀ i j : Bool, ∀ z ∈ T, |pd T i (pd T j rb) z| ≤ κ :=
    fun i j z hz => hkap.2.2.2.2.2.1 i j z hz
  have hr3 : ∀ i j k : Bool, ∀ z ∈ T, |pd T i (pd T j (pd T k rb)) z| ≤ Tc :=
    fun i j k z hz => (third_pd_le_orderNorm hTc hT hrbC i j k hz).trans hTc3
  obtain ⟨hg1, -, -⟩ := diagonal_pd3_comp hS hΨ1 hΨ1d hΨ2d hcoord hmap hrb hrb1 hrb2 true true true
  let coef : ℝ → ℝ × ℝ → ℝ := fun s q => (derivWithin Ψ I (q.2 + q.1) + s * derivWithin Ψ I (q.2 - q.1)) / 2
  let g : Bool → ℝ × ℝ → ℝ := fun j => pd T j rb ∘ diagonalGaugeRhoT Ψ
  have hσ1 : ∀ b : Bool, |(if b then (1:ℝ) else -1)| = 1 := fun b => by cases b <;> simp
  have hσm : ∀ b : Bool, |-(if b then (1:ℝ) else -1)| = 1 := fun b => by rw [abs_neg]; exact hσ1 b
  have hg0 : ∀ j, ∀ x ∈ S, |g j x| ≤ κ := fun j x hx => hr1 j _ (hmap hx)
  have hgH : ∀ j, holderSemi (α-1/2) S (g j) ≤ ENNReal.ofReal (8*Real.sqrt 2*K*κ) := by
    intro j
    have h := zSemi_le_of_lipschitz hα.le hα1.le (by positivity : (0:ℝ) ≤ 2*Real.sqrt 2*K*κ)
      hρ1 hdiam (f := g j) (fun x hx y hy => by
        have h := ZClass.abs_sub_le_of_partials hTconv (hrb1 j) (M := κ) (fun z hz => by
          refine ⟨?_, ?_⟩
          · have := hr2 true j z hz; rwa [GC3.pd_apply] at this
          · have := hr2 false j z hz; rwa [GC3.pd_apply] at this) (hmap hx) (hmap hy)
        have h2' := mul_le_mul_of_nonneg_left (hΦlip x hx y hy)
          (by positivity : (0:ℝ) ≤ Real.sqrt 2 * κ)
        change |pd T j rb (diagonalGaugeRhoT Ψ x) - pd T j rb (diagonalGaugeRhoT Ψ y)| ≤ _
        nlinarith)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h
    exact holder_le_of_zSemi (h.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  have hh0 : ∀ i j, ∀ x ∈ S, |(pd T i (pd T j rb) ∘ diagonalGaugeRhoT Ψ) x| ≤ κ :=
    fun i j x hx => hr2 i j _ (hmap hx)
  have hhZ : ∀ i j, zSemi α S (pd T i (pd T j rb) ∘ diagonalGaugeRhoT Ψ) ≤
      ENNReal.ofReal (8*Real.sqrt 2*K*Tc) := by
    intro i j
    have h := zSemi_le_of_lipschitz hα.le hα1.le (by positivity : (0:ℝ) ≤ 2*Real.sqrt 2*K*Tc)
      hρ1 hdiam (f := pd T i (pd T j rb) ∘ diagonalGaugeRhoT Ψ) (fun x hx y hy => by
        have h := ZClass.abs_sub_le_of_partials hTconv (hrb2 i j) (M := Tc) (fun z hz => by
          refine ⟨?_, ?_⟩
          · have := hr3 true i j z hz; rwa [GC3.pd_apply] at this
          · have := hr3 false i j z hz; rwa [GC3.pd_apply] at this) (hmap hx) (hmap hy)
        have h2' := mul_le_mul_of_nonneg_left (hΦlip x hx y hy)
          (by positivity : (0:ℝ) ≤ Real.sqrt 2 * Tc)
        change |pd T i (pd T j rb) (diagonalGaugeRhoT Ψ x) -
          pd T i (pd T j rb) (diagonalGaugeRhoT Ψ y)| ≤ _
        nlinarith)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hDg : ∀ a' j, (∀ x ∈ S, |pd S a' (g j) x| ≤ 2*((2*K)*κ)) ∧
      holderSemi (α-1/2) S (pd S a' (g j)) ≤ ENNReal.ofReal (2*((2*K)*(8*Real.sqrt 2*K*Tc) + 16*G*κ)) := by
    intro a' j
    obtain ⟨p1, q1⟩ := zmul_bound (by positivity) (by positivity) hκ0 (by positivity)
      (hcoefSup _ (hσ1 a')) (hcoefZ _ (hσ1 a')) (hh0 true j) (hhZ true j)
    obtain ⟨p2, q2⟩ := zmul_bound (by positivity) (by positivity) hκ0 (by positivity)
      (hcoefSup _ (hσm a')) (hcoefZ _ (hσm a')) (hh0 false j) (hhZ false j)
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [hg1 a' j hx]
      have := abs_add_le (coef (if a' then 1 else -1) x * (pd T true (pd T j rb) ∘ diagonalGaugeRhoT Ψ) x)
        (coef (-(if a' then 1 else -1)) x * (pd T false (pd T j rb) ∘ diagonalGaugeRhoT Ψ) x)
      have k1 := p1 x hx
      have k2 := p2 x hx
      simp only [coef] at this ⊢
      linarith
    · rw [holderSemi_congr_on (hg1 a' j)]
      have := zadd_bound (by positivity) (by positivity) q1 q2
      refine holder_le_of_zSemi (this.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
      ring
  exact ⟨hg0, hgH, hDg⟩

end CriticalCollapse.Gc229
