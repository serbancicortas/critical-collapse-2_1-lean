module

public import CriticalCollapse.Proofs.Gc229.PhiSecond

@[expose] public section

/-!
# CTX-GC(b), second bullet: second-order composition for any barred field

Source: L.698-701. The argument of `Gc229.phiSecond_core` for an
arbitrary `C²` barred field `f̄` on the normalised triangle with `|∂f̄| ≤ M₁`, `|∂²f̄| ≤ M₂`,
`⟨∂²f̄⟩ ≤ N₂`: used for `ω̄` (lapse, `top₂` term `[∂²ω]_β`) and `∂r̄` (radius, `[∂³r]_β`).
-/

namespace CriticalCollapse.Gc229

open Set ZClass CtxGs187 Ctx202 CtxSmall3 CentreExt CextO2 BdBondi Loc4 Loc4b DoubleNull Gc217
  Gc226
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-GC(b), second-order composition step for a barred
field: in the §2.7 setting, for a centre triangle `Δ(u₁,u₁+ℓ)`, `0 < ℓ ≤ 1`, in the region, with
finite `sup|Ψ‴|`, and a `C²` field `f̄` on the normalised triangle with `|∂f̄| ≤ M₁`,
`|∂²f̄| ≤ M₂`, `⟨∂²f̄⟩ ≤ N₂`, every second `(ρ,t)` partial of `f̄∘(Ψ×Ψ)` satisfies
`|∂_a∂_b(f̄∘Φ)| ≤ 2(8K²M₂ + 2GM₁)` and
`⟨∂_a∂_b(f̄∘Φ)⟩ ≤ 2(4K(2K C_c N₂ + 16G M₂) + 64GK M₂ + 8M₁P₃ + 16√2 K M₂ G)`. -/
theorem fieldSecond_core {Λ R a K u₁ ℓ α G c : ℝ} {N : ℕ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hK : 0 < K) (hα : 1/2 < α) (hα1 : α < 1)
    (hGdef : G = |geometryBound K a (|Λ|)|) (hcdef : c = (2*K)⁻¹) (hNc : 2 ≤ c^2*(N:ℝ))
    (hΛ : Λ < 0) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D)
    {fb : ℝ × ℝ → ℝ} {M1 M2 N2 : ℝ} (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hN2 : 0 ≤ N2)
    (hfbC : ContDiffOn ℝ 2 fb (rhoTDomain (cnNullDomain r u₁ ℓ)))
    (hfb1 : ∀ j : Bool, ∀ z ∈ rhoTDomain (cnNullDomain r u₁ ℓ),
      |pd (rhoTDomain (cnNullDomain r u₁ ℓ)) j fb z| ≤ M1)
    (hfb2 : ∀ i j : Bool, ∀ z ∈ rhoTDomain (cnNullDomain r u₁ ℓ),
      |pd (rhoTDomain (cnNullDomain r u₁ ℓ)) i (pd (rhoTDomain (cnNullDomain r u₁ ℓ)) j fb) z| ≤ M2)
    (hfbZ : ∀ i j : Bool, zSemi α (rhoTDomain (cnNullDomain r u₁ ℓ))
      (pd (rhoTDomain (cnNullDomain r u₁ ℓ)) i (pd (rhoTDomain (cnNullDomain r u₁ ℓ)) j fb)) ≤
        ENNReal.ofReal N2)
    (hP3 : supNorm1 (Icc u₁ (u₁+ℓ)) (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) ≠ ⊤)
    (aa bb : Bool) :
    let S := rhoTDomain (centreTriangle u₁ (u₁+ℓ))
    let P3 := (supNorm1 (Icc u₁ (u₁+ℓ))
      (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)))).toReal
    let Cc := (c⁻¹)^(α-1/2) + Real.sqrt 2*(c⁻¹)^(1/2:ℝ)*N*(c⁻¹)^α
    (∀ x ∈ S, |pd S aa (pd S bb (fb ∘ diagonalGaugeRhoT (coneGauge r u₁ ℓ))) x| ≤ 2*(2*(2*K)^2*M2 + M1*(2*G))) ∧
    zSemi α S (pd S aa (pd S bb (fb ∘ diagonalGaugeRhoT (coneGauge r u₁ ℓ)))) ≤
      ENNReal.ofReal (2*(2*(2*K)*((2*K)*(Cc*N2) + 16*G*M2) + 2*(2*K)*(16*G)*M2 +
        (M1*(8*P3) + 8*Real.sqrt 2*K*M2*(2*G)))) := by
  intro S P3 Cc
  subst hGdef hcdef
  set G := |geometryBound K a (|Λ|)| with hGdef
  have hG : 0 ≤ G := abs_nonneg _
  set Q := centreTriangle u₁ (u₁+ℓ) with hQdef
  set T := rhoTDomain (cnNullDomain r u₁ ℓ) with hTdef
  set Ψ := coneGauge r u₁ ℓ with hΨdef
  set I := Icc u₁ (u₁+ℓ) with hIdef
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
  have hM2onv : Convex ℝ T := by rw [hE]; exact convex_deltaJ _ _
  have hfbC : ContDiffOn ℝ 2 fb T := hfbC
  have hfb : DifferentiableOn ℝ fb T := hfbC.differentiableOn (by norm_num)
  have hfbd1 : ∀ j : Bool, DifferentiableOn ℝ (pd T j fb) T := fun j =>
    (GC3.pd_contDiffOn hT hfbC j).differentiableOn (by norm_num)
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
  have hform := diagonal_pd2_comp hS hΨ1 hΨ1d hcoord hmap hfb hfbd1 aa bb
  have hform' : EqOn (pd S aa (pd S bb (fb ∘ diagonalGaugeRhoT Ψ)))
      (pd S aa (pd S bb (fb ∘ diagonalGaugeRhoT Ψ))) S := fun _ _ => rfl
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
  have hM10 := hM1
  have hM20 := hM2
  have hφ2 := hfb2
  have hφ1 := hfb1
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
  have hg0 : ∀ j, ∀ x ∈ S, |(pd T j fb ∘ diagonalGaugeRhoT Ψ) x| ≤ M1 :=
    fun j x hx => hφ1 j _ (hmap hx)
  have hgZ : ∀ j, zSemi α S (pd T j fb ∘ diagonalGaugeRhoT Ψ) ≤ ENNReal.ofReal (8*Real.sqrt 2*K*M2) := by
    intro j
    have h := zSemi_le_of_lipschitz hα.le hα1.le (by positivity : (0:ℝ) ≤ 2*Real.sqrt 2*K*M2)
      hρ1 hdiam (f := pd T j fb ∘ diagonalGaugeRhoT Ψ) (fun x hx y hy => by
        have h := ZClass.abs_sub_le_of_partials hM2onv (hfbd1 j) (M := M2) (fun z hz => by
          refine ⟨?_, ?_⟩
          · have := hφ2 true j z hz; rwa [GC3.pd_apply] at this
          · have := hφ2 false j z hz; rwa [GC3.pd_apply] at this) (hmap hx) (hmap hy)
        have h2' := mul_le_mul_of_nonneg_left (hΦlip x hx y hy)
          (by positivity : (0:ℝ) ≤ Real.sqrt 2 * M2)
        change |pd T j fb (diagonalGaugeRhoT Ψ x) - pd T j fb (diagonalGaugeRhoT Ψ y)| ≤ _
        nlinarith)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hh0 : ∀ i j, ∀ x ∈ S, |(pd T i (pd T j fb) ∘ diagonalGaugeRhoT Ψ) x| ≤ M2 :=
    fun i j x hx => hφ2 i j _ (hmap hx)
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = (2*K)⁻¹ := ⟨_, rfl⟩
  have hc0p : 0 < c0 := by rw [hc0]; positivity
  have hcI : ∀ z ∈ I, c0 ≤ derivWithin Ψ I z ∧ derivWithin Ψ I z ≤ c0⁻¹ := by
    intro z hz
    have h := (hd1 z hz).2
    rw [hc0, inv_inv]
    refine ⟨le_trans ?_ h.1, h.2⟩
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    field_simp
    norm_num
  have hCc0 : 0 ≤ Cc := by positivity
  have hhZ : ∀ i j, zSemi α S (pd T i (pd T j fb) ∘ diagonalGaugeRhoT Ψ) ≤
      ENNReal.ofReal (Cc*N2) := by
    intro i j
    have hfin : zSemi α T (pd T i (pd T j fb)) < ⊤ := (hfbZ i j).trans_lt ENNReal.ofReal_lt_top
    have h := Cext206.Gauge3.ctxGc_zSemi_diagonal_comp hc0p hα.le hgd hcI hconv hcoord hρ N
      (by rw [hc0]; exact hNc) hmap hfin
    rw [hc0] at h
    have hH : (holderSemi (α-1/2) T (pd T i (pd T j fb))).toReal ≤ N2 := by
      exact ENNReal.toReal_le_of_le_ofReal hN2 (le_self_add.trans (hfbZ i j))
    have hW : (weightedSemi α T (pd T i (pd T j fb))).toReal ≤ N2 := by
      exact ENNReal.toReal_le_of_le_ofReal hN2 (le_add_self.trans (hfbZ i j))
    refine h.trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
      (mul_nonneg (by positivity) ENNReal.toReal_nonneg)]
    apply ENNReal.ofReal_le_ofReal
    change _ ≤ ((((2*K)⁻¹)⁻¹)^(α-1/2) + Real.sqrt 2*(((2*K)⁻¹)⁻¹)^(1/2:ℝ)*N*(((2*K)⁻¹)⁻¹)^α) * N2
    rw [add_mul]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left hH (by positivity)
    · exact mul_le_mul_of_nonneg_left hW (by positivity)
  -- assembly
  have hσ1 : ∀ b : Bool, |(if b then (1:ℝ) else -1)| = 1 := fun b => by cases b <;> simp
  have hσm : ∀ b : Bool, |-(if b then (1:ℝ) else -1)| = 1 := fun b => by rw [abs_neg]; exact hσ1 b
  have half := fun (s : ℝ) (hs : |s| = 1) (j : Bool) => half_bound (α := α) (S := S)
    (by positivity : (0:ℝ) ≤ 2*K) (by positivity : (0:ℝ) ≤ 16*G) (by positivity : (0:ℝ) ≤ 2*G)
    (by positivity : (0:ℝ) ≤ 8*P3) hM10 (by positivity : (0:ℝ) ≤ 8*Real.sqrt 2*K*M2) hM20
    (by positivity : (0:ℝ) ≤ Cc*N2)
    (hcoefSup s hs) (hcoefZ s hs) (hcoefSup _ (hσ1 aa)) (hcoefZ _ (hσ1 aa))
    (hcoefSup _ (hσm aa)) (hcoefZ _ (hσm aa)) (hh0 true j) (hhZ true j) (hh0 false j) (hhZ false j)
    (hg0 j) (hgZ j) (hdcoefSup s hs aa) (hdcoefZ s hs aa)
  obtain ⟨k1, l1⟩ := half _ (hσ1 bb) true
  obtain ⟨k2, l2⟩ := half _ (hσm bb) false
  constructor
  · intro x hx
    rw [hform' hx, hform hx]
    have := abs_add_le
      ((derivWithin Ψ I (x.2 + x.1) + (if bb then (1:ℝ) else -1) * derivWithin Ψ I (x.2 - x.1)) / 2 *
        ((derivWithin Ψ I (x.2 + x.1) + (if aa then (1:ℝ) else -1) * derivWithin Ψ I (x.2 - x.1)) / 2 *
          (pd T true (pd T true fb) ∘ diagonalGaugeRhoT Ψ) x +
         (derivWithin Ψ I (x.2 + x.1) + -(if aa then (1:ℝ) else -1) * derivWithin Ψ I (x.2 - x.1)) / 2 *
          (pd T false (pd T true fb) ∘ diagonalGaugeRhoT Ψ) x) +
        (pd T true fb ∘ diagonalGaugeRhoT Ψ) x *
          ((derivWithin (derivWithin Ψ I) I (x.2 + x.1) + (if bb then (1:ℝ) else -1) *
            ((if aa then -1 else 1) * derivWithin (derivWithin Ψ I) I (x.2 - x.1))) / 2))
      ((derivWithin Ψ I (x.2 + x.1) + -(if bb then (1:ℝ) else -1) * derivWithin Ψ I (x.2 - x.1)) / 2 *
        ((derivWithin Ψ I (x.2 + x.1) + (if aa then (1:ℝ) else -1) * derivWithin Ψ I (x.2 - x.1)) / 2 *
          (pd T true (pd T false fb) ∘ diagonalGaugeRhoT Ψ) x +
         (derivWithin Ψ I (x.2 + x.1) + -(if aa then (1:ℝ) else -1) * derivWithin Ψ I (x.2 - x.1)) / 2 *
          (pd T false (pd T false fb) ∘ diagonalGaugeRhoT Ψ) x) +
        (pd T false fb ∘ diagonalGaugeRhoT Ψ) x *
          ((derivWithin (derivWithin Ψ I) I (x.2 + x.1) + -(if bb then (1:ℝ) else -1) *
            ((if aa then -1 else 1) * derivWithin (derivWithin Ψ I) I (x.2 - x.1))) / 2))
    have a1 := k1 x hx
    have a2 := k2 x hx
    linarith
  · rw [C3Ab3Full.zSemi_congr (hform'.trans hform)]
    have := zadd_bound (by positivity) (by positivity) l1 l2
    refine this.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    ring

end CriticalCollapse.Gc229
