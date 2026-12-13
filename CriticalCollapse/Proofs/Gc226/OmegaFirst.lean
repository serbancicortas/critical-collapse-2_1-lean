module

public import CriticalCollapse.Proofs.Gc226.ScalarFirst
public import CriticalCollapse.Proofs.Cext206.GaugeLog

@[expose] public section

/-!
# CTX-GC(b), lapse first-order part of `top₁`

Source: L.687, L.698-701 (step 1: `ω = ω̄∘(Ψ×Ψ) + log Ψ′(u) +
log Ψ′(v)`; step 3: products with `Ψ′` and Lipschitz factors). The gauge term
`∂ log Ψ′(t±ρ) = ±Ψ″/Ψ′(t±ρ)` is where `[Ψ″]_β` enters `top₁`.
-/

namespace CriticalCollapse.Gc226

open Set ZClass CtxGs187 Ctx202 CtxSmall3 CentreExt CextO2 BdBondi Loc4 Loc4b DoubleNull Gc217
open scoped ENNReal

/-- CTX-GC(b), lifted logarithmic gauge factors: for `h`
positive with within-interval derivative `h'` on `I`, the within-`S` partials of
`q ↦ log h(t+ρ)` and `q ↦ log h(t−ρ)` are `(h'/h)(t+ρ)` and `∓(h'/h)(t−ρ)`. -/
theorem pd_log_lines {I : Set ℝ} {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S) {h h' : ℝ → ℝ}
    (hd : ∀ t ∈ I, HasDerivWithinAt h (h' t) I t) (hpos : ∀ t ∈ I, 0 < h t)
    (hcoord : ∀ q ∈ S, q.2 - q.1 ∈ I ∧ q.2 + q.1 ∈ I) (b : Bool) :
    EqOn (pd S b (fun q => Real.log (h (q.2 + q.1))))
        (fun q => h' (q.2 + q.1) / h (q.2 + q.1)) S ∧
      EqOn (pd S b (fun q => Real.log (h (q.2 - q.1))))
        (fun q => (if b then -1 else 1) * (h' (q.2 - q.1) / h (q.2 - q.1))) S := by
  let Lp : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ + ContinuousLinearMap.fst ℝ ℝ ℝ
  let Lm : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ
  have hLp : ∀ x, HasFDerivWithinAt (fun q : ℝ × ℝ => q.2 + q.1) Lp S x := by
    intro x
    have h := Lp.hasFDerivAt.hasFDerivWithinAt (s := S) (x := x)
    have he : (⇑Lp) = fun q : ℝ × ℝ => q.2 + q.1 := by funext q; simp [Lp]
    rwa [he] at h
  have hLm : ∀ x, HasFDerivWithinAt (fun q : ℝ × ℝ => q.2 - q.1) Lm S x := by
    intro x
    have h := Lm.hasFDerivAt.hasFDerivWithinAt (s := S) (x := x)
    have he : (⇑Lm) = fun q : ℝ × ℝ => q.2 - q.1 := by funext q; simp [Lm]
    rwa [he] at h
  constructor
  · intro x hx
    have hv := ((hd _ (hcoord x hx).2).log (hpos _ (hcoord x hx).2).ne').comp_hasFDerivWithinAt x
      (hLp x) (fun q hq => (hcoord q hq).2)
    have hv' : HasFDerivWithinAt (fun q : ℝ × ℝ => Real.log (h (q.2 + q.1)))
        ((h' (x.2 + x.1) / h (x.2 + x.1)) • Lp) S x := hv
    rw [GC3.pd_apply, hv'.fderivWithin (hS x hx)]
    cases b <;> simp [Lp]
  · intro x hx
    have hu := ((hd _ (hcoord x hx).1).log (hpos _ (hcoord x hx).1).ne').comp_hasFDerivWithinAt x
      (hLm x) (fun q hq => (hcoord q hq).1)
    have hu' : HasFDerivWithinAt (fun q : ℝ × ℝ => Real.log (h (q.2 - q.1)))
        ((h' (x.2 - x.1) / h (x.2 - x.1)) • Lm) S x := hu
    rw [GC3.pd_apply, hu'.fderivWithin (hS x hx)]
    cases b <;> simp [Lm]

/-- CTX-GC(b), lapse first-order step on one triangle: in
the §2.7 setting (development, `Λ < 0`, `0 ≤ a`, (K) on the region), for a centre triangle
`Δ(u₁,u₁+ℓ)`, `0 < ℓ ≤ 1`, in the region, with finite `Z₁^cn` and `[Ψ″]_β`, each first `(ρ,t)`
partial of the model lapse `ω = log Ω` satisfies
`[∂ω]_β ≤ 2(2K(2K)^β Z₁^cn + 8Gκ) + 2(K[Ψ″]_β + 4G²K²)`. -/
theorem omegaFirst_core {Λ R a K u₁ ℓ α : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hK : 0 < K) (ha : 0 ≤ a) (hα : 1/2 < α) (hα1 : α < 1)
    (hΛ : Λ < 0) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D)
    (hZ : zOneCn α Ω r φ u₁ ℓ ≠ ⊤)
    (hH2 : holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
      (iteratedDerivWithin 2 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) ≠ ⊤) (bb : Bool) :
    holderSemi (α-1/2) (rhoTDomain (centreTriangle u₁ (u₁+ℓ)))
        (pd (rhoTDomain (centreTriangle u₁ (u₁+ℓ))) bb (pullbackRhoT (fun p => Real.log (Ω p)))) ≤
      ENNReal.ofReal (2*(2*K*(2*K)^(α-1/2)*(zOneCn α Ω r φ u₁ ℓ).toReal +
          8*|geometryBound K a (|Λ|)| *kappaWitness K |geometryBound K a (|Λ|)| (|Λ|)) +
        2*(K*(holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
          (iteratedDerivWithin 2 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)))).toReal +
          4*|geometryBound K a (|Λ|)| ^ 2*K^2)) := by
  set G := |geometryBound K a (|Λ|)| with hGdef
  have hG : 0 ≤ G := abs_nonneg _
  set β := α - 1/2 with hβdef
  have hβ0 : 0 ≤ β := by rw [hβdef]; linarith
  have hβ1 : β ≤ 1 := by rw [hβdef]; linarith
  set Q := centreTriangle u₁ (u₁+ℓ) with hQdef
  set S := rhoTDomain Q with hSdef
  set T := rhoTDomain (cnNullDomain r u₁ ℓ) with hTdef
  set Ψ := coneGauge r u₁ ℓ with hΨdef
  set I := Icc u₁ (u₁+ℓ) with hIdef
  set Zr := (zOneCn α Ω r φ u₁ ℓ).toReal with hZrdef
  have hZr : 0 ≤ Zr := ENNReal.toReal_nonneg
  set HΨ := (holderSemi1 β I (iteratedDerivWithin 2 Ψ I)).toReal with hHΨdef
  have hHΨ : 0 ≤ HΨ := ENNReal.toReal_nonneg
  set κ := kappaWitness K G (|Λ|) with hκdef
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
  have hbox : Q ⊆ I ×ˢ I := fun p hp => ⟨⟨hp.1,hp.2.1.trans hp.2.2⟩,⟨hp.1.trans hp.2.1,hp.2.2⟩⟩
  obtain ⟨hcoord, -, hmap⟩ := GC3.setting_facts (G := Ψ) (D := cnNullDomain r u₁ ℓ) hbox rfl
    (fun p hp => hp.2.1)
  obtain ⟨-, htri, -, hclass⟩ := ctxGc_normalizedClass hΛ hdev hℓ hsub
  have hE : T = deltaJ u₁ (cnConeLength r u₁ ℓ) := by
    rw [hTdef, htri]
    exact C3Gauge.loc4Gauge_deltaJ _ _
  set ωb := (cnTriple Ω r φ u₁ ℓ).2.1 with hωbdef
  have hωbC : ContDiffOn ℝ 2 ωb T := by rw [hE]; exact hclass.2.1
  have hωb : DifferentiableOn ℝ ωb T := hωbC.differentiableOn (by norm_num)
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
  -- differentiability of the three summands
  have hΨ1C : ContDiffOn ℝ 2 (derivWithin Ψ I) I :=
    hΨc.derivWithin (uniqueDiffOn_Icc hcb) (by norm_num)
  have hlineP : ContDiff ℝ 1 (fun q : ℝ × ℝ => q.2 + q.1) := contDiff_snd.add contDiff_fst
  have hlineM : ContDiff ℝ 1 (fun q : ℝ × ℝ => q.2 - q.1) := contDiff_snd.sub contDiff_fst
  have hmP : MapsTo (fun q : ℝ × ℝ => q.2 + q.1) S I := fun q hq => (hcoord q hq).2
  have hmM : MapsTo (fun q : ℝ × ℝ => q.2 - q.1) S I := fun q hq => (hcoord q hq).1
  have hlogC : ContDiffOn ℝ 1 (fun t => Real.log (derivWithin Ψ I t)) I :=
    (hΨ1C.of_le (by norm_num)).log (fun t ht => (hΨpos t ht).ne')
  have hdLv : DifferentiableOn ℝ (fun q : ℝ × ℝ => Real.log (derivWithin Ψ I (q.2 + q.1))) S :=
    (hlogC.comp hlineP.contDiffOn hmP).differentiableOn (by norm_num)
  have hdLu : DifferentiableOn ℝ (fun q : ℝ × ℝ => Real.log (derivWithin Ψ I (q.2 - q.1))) S :=
    (hlogC.comp hlineM.contDiffOn hmM).differentiableOn (by norm_num)
  have hΨ1 : ContDiffOn ℝ 1 Ψ I := hΨc.of_le (by norm_num)
  have hdΦ : DifferentiableOn ℝ (diagonalGaugeRhoT Ψ) S := by
    have h1 : DifferentiableOn ℝ (fun q : ℝ × ℝ => (Ψ (q.2 + q.1) - Ψ (q.2 - q.1)) / 2) S :=
      (((hΨ1.comp hlineP.contDiffOn hmP).sub (hΨ1.comp hlineM.contDiffOn hmM)).div_const
        2).differentiableOn (by norm_num)
    have h2 : DifferentiableOn ℝ (fun q : ℝ × ℝ => (Ψ (q.2 + q.1) + Ψ (q.2 - q.1)) / 2) S :=
      (((hΨ1.comp hlineP.contDiffOn hmP).add (hΨ1.comp hlineM.contDiffOn hmM)).div_const
        2).differentiableOn (by norm_num)
    exact h1.prodMk h2
  have hdω : DifferentiableOn ℝ (ωb ∘ diagonalGaugeRhoT Ψ) S := hωb.comp hdΦ hmap
  -- the derivative formula
  have hΨ1d : ∀ t ∈ I, HasDerivWithinAt (derivWithin Ψ I) (derivWithin (derivWithin Ψ I) I t) I t := by
    intro t ht
    have hh := jet_hasDeriv hcb hΨc (j := 1) (by norm_num) ht
    simpa only [iteratedDerivWithin_one, iteratedDerivWithin_succ, iteratedDerivWithin_zero] using hh
  obtain ⟨hpv, hpu⟩ := pd_log_lines hS hΨ1d hΨpos hcoord bb
  have hchain := diagonal_pd_comp hS (hΨ1.differentiableOn (by norm_num)) hcoord hmap hωb bb
  set σ : ℝ := if bb = true then 1 else -1 with hσ
  have hσ1 : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
  set τ : ℝ := if bb = true then -1 else 1 with hτ
  have hτ1 : |τ| = 1 := by rw [hτ]; split_ifs <;> simp
  set e : ℝ → ℝ := fun t => derivWithin (derivWithin Ψ I) I t / derivWithin Ψ I t with hedef
  set A : ℝ × ℝ → ℝ := fun q => (derivWithin Ψ I (q.2 + q.1) + σ * derivWithin Ψ I (q.2 - q.1)) / 2
  set B : ℝ × ℝ → ℝ := fun q => (derivWithin Ψ I (q.2 + q.1) - σ * derivWithin Ψ I (q.2 - q.1)) / 2
  set g₁ : ℝ × ℝ → ℝ := pd T true ωb ∘ diagonalGaugeRhoT Ψ
  set g₂ : ℝ × ℝ → ℝ := pd T false ωb ∘ diagonalGaugeRhoT Ψ
  have hform : EqOn (pd S bb (pullbackRhoT (fun p => Real.log (Ω p))))
      (fun q => A q * g₁ q + B q * g₂ q + (τ * e (q.2 - q.1) + e (q.2 + q.1))) S := by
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
    rw [h3, hchain hq, hpv hq, hpu hq]
    rfl
  -- pointwise estimates
  have hΨlip : ∀ x ∈ I, ∀ y ∈ I, |Ψ x - Ψ y| ≤ 2*K*|x-y| := by
    have hD : ∀ t ∈ I, HasDerivWithinAt Ψ (derivWithin Ψ I t) I t := fun t ht =>
      (hΨ1.differentiableOn (by norm_num) t ht).hasDerivWithinAt
    intro x hx y hy
    exact lipschitz_of_deriv_bound hD (fun t ht => by
      rw [abs_of_pos (hΨpos t ht)]; exact (hd1 t ht).2.2) hx hy
  have hlipΨ1 : ∀ x ∈ I, ∀ y ∈ I, |derivWithin Ψ I x - derivWithin Ψ I y| ≤ 2*G*|x-y| :=
    fun x hx y hy => lipschitz_of_deriv_bound hΨ1d (fun t ht => (hd2 t ht).2) hx hy
  have hd2b : ∀ t ∈ I, |derivWithin (derivWithin Ψ I) I t| ≤ 2*G := fun t ht => (hd2 t ht).2
  have hiter2 : iteratedDerivWithin 2 Ψ I = derivWithin (derivWithin Ψ I) I := by
    funext t; rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have hH2' : ∀ x ∈ I, ∀ y ∈ I, |derivWithin (derivWithin Ψ I) I x - derivWithin (derivWithin Ψ I) I y|
      ≤ HΨ * |x - y| ^ β := by
    intro x hx y hy
    have h := abs_sub_le_holderSemi1 hH2 hx hy
    calc |derivWithin (derivWithin Ψ I) I x - derivWithin (derivWithin Ψ I) I y|
        = |iteratedDerivWithin 2 Ψ I x - iteratedDerivWithin 2 Ψ I y| := by rw [hiter2]
      _ ≤ _ := h
  have hdist : ∀ x ∈ S, ∀ y ∈ S, zDist x y ≤ 2 := by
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
  -- d ≤ 2 d^β and (2d)^β ≤ 2 d^β
  have hdβ : ∀ x ∈ S, ∀ y ∈ S, zDist x y ≤ 2 * zDist x y ^ β := by
    intro x hx y hy
    have hd0 := zDist_nonneg x y
    rcases hd0.lt_or_eq with hpos | hzero
    · have h1 : zDist x y ^ (1-β) ≤ 2 := by
        calc zDist x y ^ (1-β) ≤ 2 ^ (1-β) := Real.rpow_le_rpow hd0 (hdist x hx y hy) (by linarith)
          _ ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
      calc zDist x y = zDist x y ^ (1-β) * zDist x y ^ β := by
            rw [← Real.rpow_add hpos]; simp
        _ ≤ 2 * zDist x y ^ β := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hd0 _)
    · rw [← hzero]; exact mul_nonneg (by norm_num) (Real.rpow_nonneg le_rfl _)
  have hcoordβ : ∀ x ∈ S, ∀ y ∈ S, ∀ s : ℝ, |s| = 1 →
      |(x.2 + s*x.1) - (y.2 + s*y.1)| ≤ 2 * zDist x y ∧
      |(x.2 + s*x.1) - (y.2 + s*y.1)| ^ β ≤ 2 * zDist x y ^ β := by
    intro x hx y hy s hs
    have hxy := abs_sub_le_zDist x y
    have h1 : |(x.2 + s*x.1) - (y.2 + s*y.1)| ≤ 2 * zDist x y := by
      rw [show (x.2 + s*x.1) - (y.2 + s*y.1) = (x.2 - y.2) + s*(x.1 - y.1) by ring]
      have := abs_add_le (x.2 - y.2) (s*(x.1 - y.1))
      rw [abs_mul, hs, one_mul] at this
      linarith
    refine ⟨h1, ?_⟩
    calc |(x.2 + s*x.1) - (y.2 + s*y.1)| ^ β ≤ (2 * zDist x y) ^ β :=
          Real.rpow_le_rpow (abs_nonneg _) h1 hβ0
      _ = 2^β * zDist x y ^ β := Real.mul_rpow (by norm_num) (zDist_nonneg _ _)
      _ ≤ 2 * zDist x y ^ β := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (zDist_nonneg _ _) _)
          calc (2:ℝ)^β ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ1
            _ = 2 := Real.rpow_one 2
  have he : ∀ s : ℝ, |s| = 1 → ∀ x ∈ S, ∀ y ∈ S,
      |e (x.2 + s*x.1) - e (y.2 + s*y.1)| ≤ (K*HΨ + 4*G^2*K^2) * zDist x y ^ β := by
    intro s hs x hx y hy
    have hxI : x.2 + s*x.1 ∈ I := by
      rcases abs_eq (zero_le_one) |>.mp hs with h | h <;> subst h
      · convert (hcoord x hx).2 using 2; ring
      · convert (hcoord x hx).1 using 2; ring
    have hyI : y.2 + s*y.1 ∈ I := by
      rcases abs_eq (zero_le_one) |>.mp hs with h | h <;> subst h
      · convert (hcoord y hy).2 using 2; ring
      · convert (hcoord y hy).1 using 2; ring
    obtain ⟨hc1, hc2⟩ := hcoordβ x hx y hy s hs
    set t1 := x.2 + s*x.1
    set t2 := y.2 + s*y.1
    have hp1 := hΨpos t1 hxI
    have hp2 := hΨpos t2 hyI
    have hq1 : (derivWithin Ψ I t1)⁻¹ ≤ K/2 := by
      rw [inv_le_comm₀ hp1 (by positivity)]
      calc (K/2)⁻¹ = 2/K := by field_simp
        _ ≤ _ := (hd1 t1 hxI).2.1
    have hq2 : (derivWithin Ψ I t2)⁻¹ ≤ K/2 := by
      rw [inv_le_comm₀ hp2 (by positivity)]
      calc (K/2)⁻¹ = 2/K := by field_simp
        _ ≤ _ := (hd1 t2 hyI).2.1
    have eq : e t1 - e t2 =
        (derivWithin (derivWithin Ψ I) I t1 - derivWithin (derivWithin Ψ I) I t2) *
          (derivWithin Ψ I t1)⁻¹ +
        derivWithin (derivWithin Ψ I) I t2 *
          ((derivWithin Ψ I t2 - derivWithin Ψ I t1) * ((derivWithin Ψ I t1)⁻¹ *
            (derivWithin Ψ I t2)⁻¹)) := by
      simp only [hedef]; field_simp; ring
    rw [eq]
    have k1 : |(derivWithin (derivWithin Ψ I) I t1 - derivWithin (derivWithin Ψ I) I t2) *
        (derivWithin Ψ I t1)⁻¹| ≤ (HΨ * (2 * zDist x y ^ β)) * (K/2) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hp1)]
      exact mul_le_mul ((hH2' t1 hxI t2 hyI).trans (mul_le_mul_of_nonneg_left hc2 hHΨ)) hq1
        (inv_pos.mpr hp1).le
        (mul_nonneg hHΨ (mul_nonneg (by norm_num) (Real.rpow_nonneg (zDist_nonneg _ _) _)))
    have k2 : |derivWithin (derivWithin Ψ I) I t2 *
        ((derivWithin Ψ I t2 - derivWithin Ψ I t1) * ((derivWithin Ψ I t1)⁻¹ *
          (derivWithin Ψ I t2)⁻¹))| ≤ 2*G * ((2*G*(2*(2 * zDist x y ^ β))) * ((K/2)*(K/2))) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hp1), abs_of_pos (inv_pos.mpr hp2)]
      have hl := hlipΨ1 t2 hyI t1 hxI
      rw [abs_sub_comm t2 t1] at hl
      have hl2 : 2*G*|t1 - t2| ≤ 2*G*(2*(2 * zDist x y ^ β)) :=
        mul_le_mul_of_nonneg_left (hc1.trans (by linarith [hdβ x hx y hy])) (by positivity)
      have hzβ : 0 ≤ zDist x y ^ β := Real.rpow_nonneg (zDist_nonneg _ _) _
      have hii : 0 ≤ (derivWithin Ψ I t1)⁻¹ * (derivWithin Ψ I t2)⁻¹ :=
        mul_nonneg (inv_pos.mpr hp1).le (inv_pos.mpr hp2).le
      apply mul_le_mul (hd2b t2 hyI) _ (mul_nonneg (abs_nonneg _) hii) (by linarith)
      apply mul_le_mul (hl.trans hl2) (mul_le_mul hq1 hq2 (inv_pos.mpr hp2).le (by positivity))
        hii (mul_nonneg (by linarith) (by positivity))
    have hfin := (abs_add_le _ _).trans (add_le_add k1 k2)
    have e2 : HΨ * (2 * zDist x y ^ β) * (K/2) +
        2*G * ((2*G*(2*(2 * zDist x y ^ β))) * ((K/2)*(K/2))) =
        (K*HΨ + 4*G^2*K^2) * zDist x y ^ β := by ring
    linarith
  -- the transported lapse derivatives
  have hkap := ctxGc_normalizedKappa ha hdev hb hℓ hsub
  have hκ0 : 0 ≤ κ := le_trans zero_le_one hkap.1
  have hgsup : ∀ j : Bool, ∀ x ∈ S, |(pd T j ωb ∘ diagonalGaugeRhoT Ψ) x| ≤ κ :=
    fun j x hx => hkap.2.2.2.2.2.2.1 j _ (hmap hx)
  have hzT : ∀ j : Bool, holderSemi β T (pd T j ωb) ≤ zOneCn α Ω r φ u₁ ℓ := by
    intro j
    have hw := Znorm186.word_zSemi_le_zTop T α [j] ωb
    have hfl : Flat.flatWordDerivative T [j] ωb = pd T j ωb := by cases j <;> rfl
    rw [hfl] at hw
    have h1 : ReadyD179.zTop [j].length α T ωb ≤ zOneCn α Ω r φ u₁ ℓ := by
      unfold zOneCn CtxSmall.levelOneSize
      rw [← Znorm186.weightedSize_eq_zTop] at *
      exact le_add_self.trans le_self_add
    exact le_self_add.trans (hw.trans h1)
  have hΦlip : ∀ x ∈ S, ∀ y ∈ S,
      zDist (diagonalGaugeRhoT Ψ x) (diagonalGaugeRhoT Ψ y) ≤ 2*K * zDist x y :=
    fun x hx y hy => c3xGC_diagonalGaugeRhoT_lipschitz (by positivity) hΨlip (hcoord x hx)
      (hcoord y hy)
  have hgdiff : ∀ j : Bool, ∀ x ∈ S, ∀ y ∈ S,
      |(pd T j ωb ∘ diagonalGaugeRhoT Ψ) x - (pd T j ωb ∘ diagonalGaugeRhoT Ψ) y| ≤
        Zr * (2*K)^β * zDist x y ^ β := by
    intro j x hx y hy
    have hfin : holderSemi β T (pd T j ωb) ≠ ⊤ :=
      ne_top_of_le_ne_top hZ (hzT j)
    have h1 := abs_sub_le_holderSemi hfin (hmap hx) (hmap hy)
    have hH : (holderSemi β T (pd T j ωb)).toReal ≤ Zr := ENNReal.toReal_mono hZ (hzT j)
    have h2 : zDist (diagonalGaugeRhoT Ψ x) (diagonalGaugeRhoT Ψ y) ^ β ≤
        (2*K)^β * zDist x y ^ β := by
      rw [← Real.mul_rpow (by positivity) (zDist_nonneg _ _)]
      exact Real.rpow_le_rpow (zDist_nonneg _ _) (hΦlip x hx y hy) hβ0
    calc _ ≤ (holderSemi β T (pd T j ωb)).toReal *
          zDist (diagonalGaugeRhoT Ψ x) (diagonalGaugeRhoT Ψ y) ^ β := h1
      _ ≤ Zr * ((2*K)^β * zDist x y ^ β) :=
          mul_le_mul hH h2 (Real.rpow_nonneg (zDist_nonneg _ _) _) hZr
      _ = Zr * (2*K)^β * zDist x y ^ β := by ring
  -- the coefficients
  have hcoefLip : ∀ s : ℝ, |s| = 1 → ∀ x ∈ S, ∀ y ∈ S,
      |(derivWithin Ψ I (x.2 + x.1) + s * derivWithin Ψ I (x.2 - x.1)) / 2 -
        (derivWithin Ψ I (y.2 + y.1) + s * derivWithin Ψ I (y.2 - y.1)) / 2| ≤
        8*G * zDist x y ^ β := by
    intro s hs x hx y hy
    have hxy := abs_sub_le_zDist x y
    have hv := hlipΨ1 _ (hcoord x hx).2 _ (hcoord y hy).2
    have hu := hlipΨ1 _ (hcoord x hx).1 _ (hcoord y hy).1
    have hdv : |x.2 + x.1 - (y.2 + y.1)| ≤ 2 * zDist x y := by
      rw [show x.2 + x.1 - (y.2 + y.1) = (x.2 - y.2) + (x.1 - y.1) by ring]
      linarith [abs_add_le (x.2 - y.2) (x.1 - y.1)]
    have hdu : |x.2 - x.1 - (y.2 - y.1)| ≤ 2 * zDist x y := by
      rw [show x.2 - x.1 - (y.2 - y.1) = (x.2 - y.2) - (x.1 - y.1) by ring]
      linarith [abs_sub (x.2 - y.2) (x.1 - y.1)]
    have e : (derivWithin Ψ I (x.2 + x.1) + s * derivWithin Ψ I (x.2 - x.1)) / 2 -
        (derivWithin Ψ I (y.2 + y.1) + s * derivWithin Ψ I (y.2 - y.1)) / 2 =
        ((derivWithin Ψ I (x.2 + x.1) - derivWithin Ψ I (y.2 + y.1)) +
          s * (derivWithin Ψ I (x.2 - x.1) - derivWithin Ψ I (y.2 - y.1))) / 2 := by ring
    rw [e, abs_div, abs_two]
    have h3 := abs_add_le (derivWithin Ψ I (x.2 + x.1) - derivWithin Ψ I (y.2 + y.1))
      (s * (derivWithin Ψ I (x.2 - x.1) - derivWithin Ψ I (y.2 - y.1)))
    rw [abs_mul, hs, one_mul] at h3
    have h4 : 2*G*|x.2 + x.1 - (y.2 + y.1)| ≤ 2*G*(2*zDist x y) :=
      mul_le_mul_of_nonneg_left hdv (by linarith)
    have h5 : 2*G*|x.2 - x.1 - (y.2 - y.1)| ≤ 2*G*(2*zDist x y) :=
      mul_le_mul_of_nonneg_left hdu (by linarith)
    have h6 : 4*G*zDist x y ≤ 4*G*(2*zDist x y ^ β) :=
      mul_le_mul_of_nonneg_left (hdβ x hx y hy) (by linarith)
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    linarith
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
  have hσm : |-σ| = 1 := by rw [abs_neg]; exact hσ1
  have hprod : ∀ (F : ℝ × ℝ → ℝ) (j : Bool), (∀ x ∈ S, |F x| ≤ 2*K) →
      (∀ x ∈ S, ∀ y ∈ S, |F x - F y| ≤ 8*G * zDist x y ^ β) → ∀ x ∈ S, ∀ y ∈ S,
      |F x * (pd T j ωb ∘ diagonalGaugeRhoT Ψ) x - F y * (pd T j ωb ∘ diagonalGaugeRhoT Ψ) y| ≤
        (2*K*(2*K)^β*Zr + 8*G*κ) * zDist x y ^ β := by
    intro F j hFs hFl x hx y hy
    have hzβ : 0 ≤ zDist x y ^ β := Real.rpow_nonneg (zDist_nonneg _ _) _
    have e : F x * (pd T j ωb ∘ diagonalGaugeRhoT Ψ) x - F y * (pd T j ωb ∘ diagonalGaugeRhoT Ψ) y =
        F x * ((pd T j ωb ∘ diagonalGaugeRhoT Ψ) x - (pd T j ωb ∘ diagonalGaugeRhoT Ψ) y) +
        (pd T j ωb ∘ diagonalGaugeRhoT Ψ) y * (F x - F y) := by ring
    rw [e]
    have k1 := mul_le_mul (hFs x hx) (hgdiff j x hx y hy) (abs_nonneg _) (by positivity)
    have k2 := mul_le_mul (hgsup j y hy) (hFl x hx y hy) (abs_nonneg _) hκ0
    have k3 := abs_add_le (F x * ((pd T j ωb ∘ diagonalGaugeRhoT Ψ) x -
      (pd T j ωb ∘ diagonalGaugeRhoT Ψ) y)) ((pd T j ωb ∘ diagonalGaugeRhoT Ψ) y * (F x - F y))
    rw [abs_mul, abs_mul] at k3
    have e2 : 2*K*(Zr*(2*K)^β*zDist x y ^ β) + κ*(8*G*zDist x y ^ β) =
        (2*K*(2*K)^β*Zr + 8*G*κ) * zDist x y ^ β := by ring
    linarith
  have hAl := hprod A true (hcoefSup σ hσ1) (hcoefLip σ hσ1)
  have hBs : ∀ x ∈ S, |B x| ≤ 2*K := by
    intro x hx
    have h := hcoefSup (-σ) hσm x hx
    simpa only [neg_mul, ← sub_eq_add_neg] using h
  have hBL : ∀ x ∈ S, ∀ y ∈ S, |B x - B y| ≤ 8*G * zDist x y ^ β := by
    intro x hx y hy
    have h := hcoefLip (-σ) hσm x hx y hy
    simpa only [neg_mul, ← sub_eq_add_neg] using h
  have hBl := hprod B false hBs hBL
  have hm1 : |(-1:ℝ)| = 1 := by norm_num
  have hp1 : |(1:ℝ)| = 1 := by norm_num
  apply holderSemi_le_ofReal
  intro x hx y hy _
  rw [hform hx, hform hy]
  have hzβ : 0 ≤ zDist x y ^ β := Real.rpow_nonneg (zDist_nonneg _ _) _
  have heu : |e (x.2 - x.1) - e (y.2 - y.1)| ≤ (K*HΨ + 4*G^2*K^2) * zDist x y ^ β := by
    have h := he (-1) hm1 x hx y hy
    simpa only [neg_mul, one_mul, ← sub_eq_add_neg] using h
  have hev : |e (x.2 + x.1) - e (y.2 + y.1)| ≤ (K*HΨ + 4*G^2*K^2) * zDist x y ^ β := by
    have h := he 1 hp1 x hx y hy
    simpa only [one_mul] using h
  have hA' := hAl x hx y hy
  have hB' := hBl x hx y hy
  have hE : |(τ * e (x.2 - x.1) + e (x.2 + x.1)) - (τ * e (y.2 - y.1) + e (y.2 + y.1))| ≤
      2*((K*HΨ + 4*G^2*K^2) * zDist x y ^ β) := by
    rw [show (τ * e (x.2 - x.1) + e (x.2 + x.1)) - (τ * e (y.2 - y.1) + e (y.2 + y.1)) =
      τ * (e (x.2 - x.1) - e (y.2 - y.1)) + (e (x.2 + x.1) - e (y.2 + y.1)) by ring]
    have := abs_add_le (τ * (e (x.2 - x.1) - e (y.2 - y.1))) (e (x.2 + x.1) - e (y.2 + y.1))
    rw [abs_mul, hτ1, one_mul] at this
    linarith
  have hsplit : (A x * g₁ x + B x * g₂ x + (τ * e (x.2 - x.1) + e (x.2 + x.1))) -
      (A y * g₁ y + B y * g₂ y + (τ * e (y.2 - y.1) + e (y.2 + y.1))) =
      (A x * g₁ x - A y * g₁ y) + (B x * g₂ x - B y * g₂ y) +
      ((τ * e (x.2 - x.1) + e (x.2 + x.1)) - (τ * e (y.2 - y.1) + e (y.2 + y.1))) := by ring
  rw [hsplit]
  have t1 := abs_add_le ((A x * g₁ x - A y * g₁ y) + (B x * g₂ x - B y * g₂ y))
    ((τ * e (x.2 - x.1) + e (x.2 + x.1)) - (τ * e (y.2 - y.1) + e (y.2 + y.1)))
  have t2 := abs_add_le (A x * g₁ x - A y * g₁ y) (B x * g₂ x - B y * g₂ y)
  have e3 : (2*K*(2*K)^β*Zr + 8*G*κ) * zDist x y ^ β + (2*K*(2*K)^β*Zr + 8*G*κ) * zDist x y ^ β +
      2*((K*HΨ + 4*G^2*K^2) * zDist x y ^ β) =
      (2*(2*K*(2*K)^β*Zr + 8*G*κ) + 2*(K*HΨ + 4*G^2*K^2)) * zDist x y ^ β := by ring
  linarith

/-- CTX-GC(b), lapse part of `top₁`: there is
`C > 0` depending only on `(K,a,|Λ|,α)` (fixed before the fields and the triangle) such that in
the §2.7 setting (development, `Λ < 0`, `0 ≤ a`, (K) on the region `Δ(0,a)`), for every centre
triangle `Δ(u₁,u₁+ℓ)`, `0 < ℓ ≤ 1`, in the region, both first `(ρ,t)` partials of the model
lapse `ω = log Ω` satisfy `[∂ω]_β ≤ C(1 + Z₁^cn + [Ψ″]_β)` (extended norms, no finiteness
premise). This is the `[∂ω]_β` summand of `top₁ ≤ C(K)(1 + Z₁^cn + [Ψ″]_β)`. -/
theorem ctxGc_b_omegaFirst (K a L α : ℝ) (hK : 0 < K) (ha : 0 ≤ a) (hα : 1/2 < α)
    (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Λ R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ) (u₁ ℓ : ℝ),
      Λ < 0 → |Λ| = L → IsDevelopment 2 Λ R d D Ω r φ →
      LowerBounds K (lowerRegion a D) D Ω r φ →
      0 < ℓ → ℓ ≤ 1 → centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D →
      ∀ b : Bool,
        holderSemi (α-1/2) (rhoTDomain (centreTriangle u₁ (u₁+ℓ)))
            (pd (rhoTDomain (centreTriangle u₁ (u₁+ℓ))) b (pullbackRhoT (fun p => Real.log (Ω p)))) ≤
          ENNReal.ofReal C * (1 + zOneCn α Ω r φ u₁ ℓ +
            holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
              (iteratedDerivWithin 2 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)))) := by
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = |geometryBound K a L| := ⟨_, rfl⟩
  have hG : 0 ≤ G := by rw [hGdef]; exact abs_nonneg _
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = kappaWitness K G L := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκdef, kappaWitness]; exact zero_le_one.trans (le_max_left _ _)
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = (2*K)^(α-1/2) := ⟨_, rfl⟩
  have hP : 0 ≤ P := by rw [hPdef]; exact Real.rpow_nonneg (by positivity) _
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = 2*(2*K*P) + 2*(8*G*κ) + 2*K + 2*(4*G^2*K^2) + 1 := ⟨_, rfl⟩
  have hC : 0 < C := by rw [hCdef]; positivity
  refine ⟨C, hC, ?_⟩
  intro Λ R d D Ω r φ u₁ ℓ hΛ hL hdev hb hℓ hℓ1 hsub bb
  have hCne : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  by_cases hZ : zOneCn α Ω r φ u₁ ℓ = ⊤
  · rw [hZ]; simp [ENNReal.mul_top hCne]
  by_cases hH : holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
      (iteratedDerivWithin 2 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) = ⊤
  · rw [hH]; simp [ENNReal.mul_top hCne]
  have h := omegaFirst_core hK ha hα hα1 hΛ hdev hb hℓ hℓ1 hsub hZ hH bb
  rw [hL, ← hGdef, ← hκdef, ← hPdef] at h
  refine h.trans ?_
  have hZr : 0 ≤ (zOneCn α Ω r φ u₁ ℓ).toReal := ENNReal.toReal_nonneg
  have hHr : 0 ≤ (holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
      (iteratedDerivWithin 2 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)))).toReal := ENNReal.toReal_nonneg
  have hR : ENNReal.ofReal C * (1 + zOneCn α Ω r φ u₁ ℓ + holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
        (iteratedDerivWithin 2 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)))) =
      ENNReal.ofReal (C * (1 + (zOneCn α Ω r φ u₁ ℓ).toReal + (holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
        (iteratedDerivWithin 2 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)))).toReal)) := by
    rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add (by positivity) hHr,
      ENNReal.ofReal_add zero_le_one hZr, ENNReal.ofReal_one, ENNReal.ofReal_toReal hZ,
      ENNReal.ofReal_toReal hH]
  rw [hR]
  apply ENNReal.ofReal_le_ofReal
  rw [hCdef]
  generalize (zOneCn α Ω r φ u₁ ℓ).toReal = Zr at hZr ⊢
  generalize (holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
      (iteratedDerivWithin 2 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)))).toReal = Hr at hHr ⊢
  have e : (2*(2*K*P) + 2*(8*G*κ) + 2*K + 2*(4*G^2*K^2) + 1) * (1 + Zr + Hr) -
      (2*(2*K*P*Zr + 8*G*κ) + 2*(K*Hr + 4*G^2*K^2)) =
      2*(2*K*P) + 2*(8*G*κ)*(Zr + Hr) + 2*K*(1 + Zr) + 2*(4*G^2*K^2)*(Zr + Hr) + 1 + Zr + Hr +
        2*(2*K*P)*Hr := by ring
  have h0 : 0 ≤ 2*(2*K*P) + 2*(8*G*κ)*(Zr + Hr) + 2*K*(1 + Zr) + 2*(4*G^2*K^2)*(Zr + Hr) + 1 +
      Zr + Hr + 2*(2*K*P)*Hr := by positivity
  linarith

end CriticalCollapse.Gc226
