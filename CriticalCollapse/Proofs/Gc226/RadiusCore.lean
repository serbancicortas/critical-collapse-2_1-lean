module

public import CriticalCollapse.Proofs.Gc226.RadiusSecond

@[expose] public section

/-!
# CTX-GC(b), the `[∂²r]_β` summand of `top₁`

Source: L.687, L.698-701. See `RadiusSecond.lean`.
-/

namespace CriticalCollapse.Gc226

open Set ZClass CtxGs187 Ctx202 CtxSmall3 CentreExt CextO2 BdBondi Loc4 Loc4b DoubleNull Gc217
open scoped ENNReal

/-- CTX-GC(b), radius second-order step on one triangle: in
the §2.7 setting (development, `Λ < 0`, `0 ≤ a`, (K) on the region), for a centre triangle
`Δ(u₁,u₁+ℓ)`, `0 < ℓ ≤ 1`, in the region, with finite `Z₁^cn` and `[Ψ″]_β`, each second
`(ρ,t)` partial of the model radius satisfies
`[∂²r]_β ≤ 16K²(2K)^β Z₁^cn + 4κ[Ψ″]_β + (128 + 16√2)GKκ`. -/
theorem radiusSecond_core {Λ R a K u₁ ℓ α : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hK : 0 < K) (ha : 0 ≤ a) (hα : 1/2 < α) (hα1 : α < 1)
    (hΛ : Λ < 0) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D)
    (hZ : zOneCn α Ω r φ u₁ ℓ ≠ ⊤)
    (hH2 : holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
      (iteratedDerivWithin 2 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) ≠ ⊤) (aa bb : Bool) :
    holderSemi (α-1/2) (rhoTDomain (centreTriangle u₁ (u₁+ℓ)))
        (pd (rhoTDomain (centreTriangle u₁ (u₁+ℓ))) aa
          (pd (rhoTDomain (centreTriangle u₁ (u₁+ℓ))) bb (pullbackRhoT r))) ≤
      ENNReal.ofReal (16*K^2*(2*K)^(α-1/2)*(zOneCn α Ω r φ u₁ ℓ).toReal +
        4*kappaWitness K |geometryBound K a (|Λ|)| (|Λ|) *
          (holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
            (iteratedDerivWithin 2 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)))).toReal +
        (128 + 16*Real.sqrt 2)*|geometryBound K a (|Λ|)| * K *
          kappaWitness K |geometryBound K a (|Λ|)| (|Λ|)) := by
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
  set P := (2*K)^β with hPdef
  have hP : 0 ≤ P := Real.rpow_nonneg (by positivity) _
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
  have hT : UniqueDiffOn ℝ T := by rw [hE]; exact uniqueDiffOn_deltaJ u₁ (by
    obtain ⟨h0, -⟩ := ctxGc_normalizedClass hΛ hdev hℓ hsub; exact h0)
  have hTconv : Convex ℝ T := by rw [hE]; exact convex_deltaJ _ _
  set rb := (cnTriple Ω r φ u₁ ℓ).1 with hrbdef
  have hrbC : ContDiffOn ℝ 3 rb T := by rw [hE]; exact hclass.1
  have hrb : DifferentiableOn ℝ rb T := hrbC.differentiableOn (by norm_num)
  have hrb1 : ∀ j : Bool, ContDiffOn ℝ 2 (pd T j rb) T := fun j => GC3.pd_contDiffOn hT hrbC j
  have hrb1d : ∀ j : Bool, DifferentiableOn ℝ (pd T j rb) T :=
    fun j => (hrb1 j).differentiableOn (by norm_num)
  -- the radius law
  have hlaw : EqOn (pullbackRhoT r) (rb ∘ diagonalGaugeRhoT Ψ) S := by
    intro q hq
    exact c3xGC_pullback_field (f := cnField r u₁ ℓ r)
      (fun p hp => ctxGc_field_chain hgd.strictMonoOn.injOn hp) hq
  have hΨ1 : ContDiffOn ℝ 1 Ψ I := hΨc.of_le (by norm_num)
  have hΨ1C : ContDiffOn ℝ 2 (derivWithin Ψ I) I :=
    hΨc.derivWithin (uniqueDiffOn_Icc hcb) (by norm_num)
  have hlineP : ContDiff ℝ 1 (fun q : ℝ × ℝ => q.2 + q.1) := contDiff_snd.add contDiff_fst
  have hlineM : ContDiff ℝ 1 (fun q : ℝ × ℝ => q.2 - q.1) := contDiff_snd.sub contDiff_fst
  have hmP : MapsTo (fun q : ℝ × ℝ => q.2 + q.1) S I := fun q hq => (hcoord q hq).2
  have hmM : MapsTo (fun q : ℝ × ℝ => q.2 - q.1) S I := fun q hq => (hcoord q hq).1
  have hdΦ : DifferentiableOn ℝ (diagonalGaugeRhoT Ψ) S := by
    have h1 : DifferentiableOn ℝ (fun q : ℝ × ℝ => (Ψ (q.2 + q.1) - Ψ (q.2 - q.1)) / 2) S :=
      (((hΨ1.comp hlineP.contDiffOn hmP).sub (hΨ1.comp hlineM.contDiffOn hmM)).div_const
        2).differentiableOn (by norm_num)
    have h2 : DifferentiableOn ℝ (fun q : ℝ × ℝ => (Ψ (q.2 + q.1) + Ψ (q.2 - q.1)) / 2) S :=
      (((hΨ1.comp hlineP.contDiffOn hmP).add (hΨ1.comp hlineM.contDiffOn hmM)).div_const
        2).differentiableOn (by norm_num)
    exact h1.prodMk h2
  have hΨ1d : ∀ t ∈ I, HasDerivWithinAt (derivWithin Ψ I) (derivWithin (derivWithin Ψ I) I t) I t := by
    intro t ht
    have hh := jet_hasDeriv hcb hΨc (j := 1) (by norm_num) ht
    simpa only [iteratedDerivWithin_one, iteratedDerivWithin_succ, iteratedDerivWithin_zero] using hh
  have hΨpos : ∀ t ∈ I, 0 < derivWithin Ψ I t :=
    fun t ht => (by positivity : (0:ℝ) < 2/K).trans_le (hd1 t ht).2.1
  -- the chain coefficients
  let coef : ℝ → ℝ × ℝ → ℝ := fun s q => (derivWithin Ψ I (q.2 + q.1) + s * derivWithin Ψ I (q.2 - q.1)) / 2
  let dcoef : ℝ → Bool → ℝ × ℝ → ℝ := fun s b q =>
    (derivWithin (derivWithin Ψ I) I (q.2 + q.1) +
      s * ((if b then -1 else 1) * derivWithin (derivWithin Ψ I) I (q.2 - q.1))) / 2
  have hcoefd : ∀ s : ℝ, DifferentiableOn ℝ (coef s) S := fun s =>
    ((((hΨ1C.of_le (by norm_num)).comp hlineP.contDiffOn hmP).add
      (contDiffOn_const.mul ((hΨ1C.of_le (by norm_num)).comp hlineM.contDiffOn hmM))).div_const
        2 |>.differentiableOn (by norm_num) : DifferentiableOn ℝ (coef s) S)
  have hpdcoef : ∀ s : ℝ, ∀ b : Bool, EqOn (pd S b (coef s)) (dcoef s b) S :=
    fun s b => pd_coef hS hΨ1d hcoord s b
  let σ : Bool → ℝ := fun b => if b then 1 else -1
  let g : Bool → ℝ × ℝ → ℝ := fun j => pd T j rb ∘ diagonalGaugeRhoT Ψ
  let h2 : Bool → Bool → ℝ × ℝ → ℝ := fun i j => pd T i (pd T j rb) ∘ diagonalGaugeRhoT Ψ
  have hgd' : ∀ j, DifferentiableOn ℝ (g j) S := fun j => (hrb1d j).comp hdΦ hmap
  -- first derivative formula
  have hfirst : ∀ b, EqOn (pd S b (pullbackRhoT r))
      (fun q => coef (σ b) q * g true q + coef (-σ b) q * g false q) S := by
    intro b q hq
    rw [GC3.pd_congr hlaw b hq, diagonal_pd_comp hS (hΨ1.differentiableOn (by norm_num)) hcoord
      hmap hrb b hq]
    simp only [coef, σ, g, Function.comp_apply]
    cases b <;> simp <;> ring
  have hsecond_g : ∀ a j, EqOn (pd S a (g j))
      (fun q => coef (σ a) q * h2 true j q + coef (-σ a) q * h2 false j q) S := by
    intro a j q hq
    rw [diagonal_pd_comp hS (hΨ1.differentiableOn (by norm_num)) hcoord hmap (hrb1d j) a hq]
    simp only [coef, σ, h2, Function.comp_apply]
    cases a <;> simp <;> ring
  have hform : EqOn (pd S aa (pd S bb (pullbackRhoT r)))
      (fun q => (coef (σ bb) q * (coef (σ aa) q * h2 true true q + coef (-σ aa) q * h2 false true q) +
          g true q * dcoef (σ bb) aa q) +
        (coef (-σ bb) q * (coef (σ aa) q * h2 true false q + coef (-σ aa) q * h2 false false q) +
          g false q * dcoef (-σ bb) aa q)) S := by
    intro q hq
    have hd1' : DifferentiableOn ℝ (fun q => coef (σ bb) q * g true q) S :=
      (hcoefd _).mul (hgd' true)
    have hd2' : DifferentiableOn ℝ (fun q => coef (-σ bb) q * g false q) S :=
      (hcoefd _).mul (hgd' false)
    rw [GC3.pd_congr (hfirst bb) aa hq]
    have e1 := GC3.pd_add hS hd1' hd2' aa hq
    simp only [Pi.add_apply] at e1
    change pd S aa ((fun q => coef (σ bb) q * g true q) + (fun q => coef (-σ bb) q * g false q)) q = _
    rw [e1]
    have m1 := GC3.pd_mul hS (hcoefd (σ bb)) (hgd' true) aa hq
    have m2 := GC3.pd_mul hS (hcoefd (-σ bb)) (hgd' false) aa hq
    simp only [Pi.add_apply, Pi.mul_apply] at m1 m2
    change pd S aa (coef (σ bb) * g true) q + pd S aa (coef (-σ bb) * g false) q = _
    rw [m1, m2, hsecond_g aa true hq, hsecond_g aa false hq, hpdcoef _ _ hq, hpdcoef _ _ hq]
  -- pointwise estimates
  have hkap := ctxGc_normalizedKappa ha hdev hb hℓ hsub
  have hκ0 : 0 ≤ κ := le_trans zero_le_one hkap.1
  have hrb1b : ∀ j : Bool, ∀ z ∈ T, |pd T j rb z| ≤ κ := fun j z hz => hkap.2.2.2.2.1 j z hz
  have hrb2b : ∀ i j : Bool, ∀ z ∈ T, |pd T i (pd T j rb) z| ≤ κ :=
    fun i j z hz => hkap.2.2.2.2.2.1 i j z hz
  have hΨlip : ∀ x ∈ I, ∀ y ∈ I, |Ψ x - Ψ y| ≤ 2*K*|x-y| := by
    have hD : ∀ t ∈ I, HasDerivWithinAt Ψ (derivWithin Ψ I t) I t := fun t ht =>
      (hΨ1.differentiableOn (by norm_num) t ht).hasDerivWithinAt
    intro x hx y hy
    exact lipschitz_of_deriv_bound hD (fun t ht => by
      rw [abs_of_pos (hΨpos t ht)]; exact (hd1 t ht).2.2) hx hy
  have hlipΨ1 : ∀ x ∈ I, ∀ y ∈ I, |derivWithin Ψ I x - derivWithin Ψ I y| ≤ 2*G*|x-y| :=
    fun x hx y hy => lipschitz_of_deriv_bound hΨ1d (fun t ht => (hd2 t ht).2) hx hy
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
  have hlineβ : ∀ x ∈ S, ∀ y ∈ S, ∀ s : ℝ, |s| = 1 →
      |(x.2 + s*x.1) - (y.2 + s*y.1)| ^ β ≤ 2 * zDist x y ^ β := by
    intro x hx y hy s hs
    have hxy := abs_sub_le_zDist x y
    have h1 : |(x.2 + s*x.1) - (y.2 + s*y.1)| ≤ 2 * zDist x y := by
      rw [show (x.2 + s*x.1) - (y.2 + s*y.1) = (x.2 - y.2) + s*(x.1 - y.1) by ring]
      have := abs_add_le (x.2 - y.2) (s*(x.1 - y.1))
      rw [abs_mul, hs, one_mul] at this
      linarith
    calc |(x.2 + s*x.1) - (y.2 + s*y.1)| ^ β ≤ (2 * zDist x y) ^ β :=
          Real.rpow_le_rpow (abs_nonneg _) h1 hβ0
      _ = 2^β * zDist x y ^ β := Real.mul_rpow (by norm_num) (zDist_nonneg _ _)
      _ ≤ 2 * zDist x y ^ β := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (zDist_nonneg _ _) _)
          calc (2:ℝ)^β ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ1
            _ = 2 := Real.rpow_one 2
  have hσ1 : ∀ b, |σ b| = 1 := fun b => by cases b <;> simp [σ]
  have hσm : ∀ b, |-σ b| = 1 := fun b => by rw [abs_neg]; exact hσ1 b
  -- coefficient bounds
  have hcoefLip : ∀ s : ℝ, |s| = 1 → ∀ x ∈ S, ∀ y ∈ S,
      |coef s x - coef s y| ≤ 8*G * zDist x y ^ β := by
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
    have e : coef s x - coef s y =
        ((derivWithin Ψ I (x.2 + x.1) - derivWithin Ψ I (y.2 + y.1)) +
          s * (derivWithin Ψ I (x.2 - x.1) - derivWithin Ψ I (y.2 - y.1))) / 2 := by
      simp only [coef]; ring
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
  have hcoefSup : ∀ s : ℝ, |s| = 1 → ∀ x ∈ S, |coef s x| ≤ 2*K := by
    intro s hs x hx
    have h1 := (hd1 _ (hcoord x hx).2).2
    have h2 := (hd1 _ (hcoord x hx).1).2
    simp only [coef]
    rw [abs_div, abs_two, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    have h3 := abs_add_le (derivWithin Ψ I (x.2 + x.1)) (s * derivWithin Ψ I (x.2 - x.1))
    rw [abs_mul, hs, one_mul] at h3
    have h4 : |derivWithin Ψ I (x.2 + x.1)| ≤ 2*K := by
      rw [abs_of_pos ((by positivity : (0:ℝ) < 2/K).trans_le h1.1)]; exact h1.2
    have h5 : |derivWithin Ψ I (x.2 - x.1)| ≤ 2*K := by
      rw [abs_of_pos ((by positivity : (0:ℝ) < 2/K).trans_le h2.1)]; exact h2.2
    linarith
  have hdcoefSup : ∀ s : ℝ, |s| = 1 → ∀ b, ∀ x ∈ S, |dcoef s b x| ≤ 2*G := by
    intro s hs b x hx
    simp only [dcoef]
    rw [abs_div, abs_two, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    have h3 := abs_add_le (derivWithin (derivWithin Ψ I) I (x.2 + x.1))
      (s * ((if b then -1 else 1) * derivWithin (derivWithin Ψ I) I (x.2 - x.1)))
    have hb1 : |(if b then (-1:ℝ) else 1)| = 1 := by cases b <;> simp
    rw [abs_mul, abs_mul, hs, hb1, one_mul, one_mul] at h3
    have h4 := (hd2 _ (hcoord x hx).2).2
    have h5 := (hd2 _ (hcoord x hx).1).2
    linarith
  have hdcoefLip : ∀ s : ℝ, |s| = 1 → ∀ b, ∀ x ∈ S, ∀ y ∈ S,
      |dcoef s b x - dcoef s b y| ≤ 2*HΨ * zDist x y ^ β := by
    intro s hs b x hx y hy
    have hb1 : |(if b then (-1:ℝ) else 1)| = 1 := by cases b <;> simp
    have hv := hH2' _ (hcoord x hx).2 _ (hcoord y hy).2
    have hu := hH2' _ (hcoord x hx).1 _ (hcoord y hy).1
    have hv2 : |x.2 + x.1 - (y.2 + y.1)| ^ β ≤ 2 * zDist x y ^ β := by
      have := hlineβ x hx y hy 1 (by norm_num)
      simpa only [one_mul] using this
    have hu2 : |x.2 - x.1 - (y.2 - y.1)| ^ β ≤ 2 * zDist x y ^ β := by
      have := hlineβ x hx y hy (-1) (by norm_num)
      simpa only [neg_mul, one_mul, ← sub_eq_add_neg] using this
    have e : dcoef s b x - dcoef s b y =
        ((derivWithin (derivWithin Ψ I) I (x.2 + x.1) - derivWithin (derivWithin Ψ I) I (y.2 + y.1)) +
          s * ((if b then -1 else 1) * (derivWithin (derivWithin Ψ I) I (x.2 - x.1) -
            derivWithin (derivWithin Ψ I) I (y.2 - y.1)))) / 2 := by
      simp only [dcoef]; ring
    rw [e, abs_div, abs_two]
    have h3 := abs_add_le
      (derivWithin (derivWithin Ψ I) I (x.2 + x.1) - derivWithin (derivWithin Ψ I) I (y.2 + y.1))
      (s * ((if b then -1 else 1) * (derivWithin (derivWithin Ψ I) I (x.2 - x.1) -
            derivWithin (derivWithin Ψ I) I (y.2 - y.1))))
    rw [abs_mul, abs_mul, hs, hb1, one_mul, one_mul] at h3
    have h4 := mul_le_mul_of_nonneg_left hv2 hHΨ
    have h5 := mul_le_mul_of_nonneg_left hu2 hHΨ
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    linarith
  -- transported derivative bounds
  have hΦlip : ∀ x ∈ S, ∀ y ∈ S,
      zDist (diagonalGaugeRhoT Ψ x) (diagonalGaugeRhoT Ψ y) ≤ 2*K * zDist x y :=
    fun x hx y hy => c3xGC_diagonalGaugeRhoT_lipschitz (by positivity) hΨlip (hcoord x hx)
      (hcoord y hy)
  have hgsup : ∀ j, ∀ x ∈ S, |g j x| ≤ κ := fun j x hx => hrb1b j _ (hmap hx)
  have hh2sup : ∀ i j, ∀ x ∈ S, |h2 i j x| ≤ κ := fun i j x hx => hrb2b i j _ (hmap hx)
  have hglip : ∀ j, ∀ x ∈ S, ∀ y ∈ S, |g j x - g j y| ≤ (4*Real.sqrt 2*K*κ) * zDist x y ^ β := by
    intro j x hx y hy
    have h := ZClass.abs_sub_le_of_partials hTconv (hrb1d j) (M := κ) (fun z hz => by
      refine ⟨?_, ?_⟩
      · have := hrb2b true j z hz; rwa [GC3.pd_apply] at this
      · have := hrb2b false j z hz; rwa [GC3.pd_apply] at this) (hmap hx) (hmap hy)
    have h2' := mul_le_mul_of_nonneg_left (hΦlip x hx y hy)
      (by positivity : (0:ℝ) ≤ Real.sqrt 2 * κ)
    have h3 := mul_le_mul_of_nonneg_left (hdβ x hx y hy)
      (by positivity : (0:ℝ) ≤ Real.sqrt 2 * κ * (2*K))
    change |pd T j rb (diagonalGaugeRhoT Ψ x) - pd T j rb (diagonalGaugeRhoT Ψ y)| ≤ _
    nlinarith
  have hzT2 : ∀ i j : Bool, holderSemi β T (pd T i (pd T j rb)) ≤ zOneCn α Ω r φ u₁ ℓ := by
    intro i j
    have hw := Znorm186.word_zSemi_le_zTop T α [j, i] rb
    have hfl : Flat.flatWordDerivative T [j, i] rb = pd T i (pd T j rb) := by
      cases i <;> cases j <;> rfl
    rw [hfl] at hw
    have h1 : ReadyD179.zTop [j, i].length α T rb ≤ zOneCn α Ω r φ u₁ ℓ := by
      unfold zOneCn CtxSmall.levelOneSize
      rw [← Znorm186.weightedSize_eq_zTop] at *
      exact le_self_add.trans le_self_add
    exact le_self_add.trans (hw.trans h1)
  have hh2lip : ∀ i j, ∀ x ∈ S, ∀ y ∈ S, |h2 i j x - h2 i j y| ≤ (Zr * P) * zDist x y ^ β := by
    intro i j x hx y hy
    have hfin : holderSemi β T (pd T i (pd T j rb)) ≠ ⊤ := ne_top_of_le_ne_top hZ (hzT2 i j)
    have h1 := abs_sub_le_holderSemi hfin (hmap hx) (hmap hy)
    have hH : (holderSemi β T (pd T i (pd T j rb))).toReal ≤ Zr := ENNReal.toReal_mono hZ (hzT2 i j)
    have h2' : zDist (diagonalGaugeRhoT Ψ x) (diagonalGaugeRhoT Ψ y) ^ β ≤ P * zDist x y ^ β := by
      rw [hPdef, ← Real.mul_rpow (by positivity) (zDist_nonneg _ _)]
      exact Real.rpow_le_rpow (zDist_nonneg _ _) (hΦlip x hx y hy) hβ0
    change |pd T i (pd T j rb) (diagonalGaugeRhoT Ψ x) - pd T i (pd T j rb) (diagonalGaugeRhoT Ψ y)| ≤ _
    calc _ ≤ (holderSemi β T (pd T i (pd T j rb))).toReal *
          zDist (diagonalGaugeRhoT Ψ x) (diagonalGaugeRhoT Ψ y) ^ β := h1
      _ ≤ Zr * (P * zDist x y ^ β) :=
          mul_le_mul hH h2' (Real.rpow_nonneg (zDist_nonneg _ _) _) hZr
      _ = Zr * P * zDist x y ^ β := by ring
  -- assembly
  have hsum : ∀ p q p' q' : ℝ, |(p + q) - (p' + q')| ≤ |p - p'| + |q - q'| := by
    intro p q p' q'
    rw [show (p + q) - (p' + q') = (p - p') + (q - q') by ring]
    exact abs_add_le _ _
  have half : ∀ s : ℝ, |s| = 1 → ∀ j, ∀ x ∈ S, ∀ y ∈ S,
      |(coef s x * (coef (σ aa) x * h2 true j x + coef (-σ aa) x * h2 false j x) +
          g j x * dcoef s aa x) -
        (coef s y * (coef (σ aa) y * h2 true j y + coef (-σ aa) y * h2 false j y) +
          g j y * dcoef s aa y)| ≤
        (8*K^2*P*Zr + 64*G*K*κ + 2*κ*HΨ + 8*Real.sqrt 2*G*K*κ) * zDist x y ^ β := by
    intro s hs j x hx y hy
    have hw : 0 ≤ zDist x y ^ β := Real.rpow_nonneg (zDist_nonneg _ _) _
    have p1 := abs_mul_sub_le (hcoefSup (σ aa) (hσ1 aa) x hx) (hh2sup true j y hy)
      (hcoefLip (σ aa) (hσ1 aa) x hx y hy) (hh2lip true j x hx y hy) (by positivity) hκ0
    have p2 := abs_mul_sub_le (hcoefSup (-σ aa) (hσm aa) x hx) (hh2sup false j y hy)
      (hcoefLip (-σ aa) (hσm aa) x hx y hy) (hh2lip false j x hx y hy) (by positivity) hκ0
    have hM1sup : ∀ z ∈ S, |coef (σ aa) z * h2 true j z + coef (-σ aa) z * h2 false j z| ≤ 4*K*κ := by
      intro z hz
      have a1 := mul_le_mul (hcoefSup (σ aa) (hσ1 aa) z hz) (hh2sup true j z hz) (abs_nonneg _)
        (by positivity)
      have a2 := mul_le_mul (hcoefSup (-σ aa) (hσm aa) z hz) (hh2sup false j z hz) (abs_nonneg _)
        (by positivity)
      have := abs_add_le (coef (σ aa) z * h2 true j z) (coef (-σ aa) z * h2 false j z)
      rw [abs_mul, abs_mul] at this
      linarith
    have hM1lip : |(coef (σ aa) x * h2 true j x + coef (-σ aa) x * h2 false j x) -
        (coef (σ aa) y * h2 true j y + coef (-σ aa) y * h2 false j y)| ≤
        (4*K*(Zr*P) + 16*G*κ) * zDist x y ^ β := by
      have := hsum (coef (σ aa) x * h2 true j x) (coef (-σ aa) x * h2 false j x)
        (coef (σ aa) y * h2 true j y) (coef (-σ aa) y * h2 false j y)
      nlinarith
    have p3 := abs_mul_sub_le (hcoefSup s hs x hx) (hM1sup y hy) (hcoefLip s hs x hx y hy) hM1lip
      (by positivity) (by positivity)
    have p4 := abs_mul_sub_le (hgsup j x hx) (hdcoefSup s hs aa y hy) (hglip j x hx y hy)
      (hdcoefLip s hs aa x hx y hy) hκ0 (by linarith)
    have := hsum (coef s x * (coef (σ aa) x * h2 true j x + coef (-σ aa) x * h2 false j x))
      (g j x * dcoef s aa x)
      (coef s y * (coef (σ aa) y * h2 true j y + coef (-σ aa) y * h2 false j y))
      (g j y * dcoef s aa y)
    have e : (2*K*(4*K*(Zr*P) + 16*G*κ) + 4*K*κ*(8*G)) * zDist x y ^ β +
        (κ*(2*HΨ) + 2*G*(4*Real.sqrt 2*K*κ)) * zDist x y ^ β =
        (8*K^2*P*Zr + 64*G*K*κ + 2*κ*HΨ + 8*Real.sqrt 2*G*K*κ) * zDist x y ^ β := by ring
    linarith
  apply holderSemi_le_ofReal
  intro x hx y hy _
  rw [hform hx, hform hy]
  have k1 := half (σ bb) (hσ1 bb) true x hx y hy
  have k2 := half (-σ bb) (hσm bb) false x hx y hy
  have := hsum
    (coef (σ bb) x * (coef (σ aa) x * h2 true true x + coef (-σ aa) x * h2 false true x) +
      g true x * dcoef (σ bb) aa x)
    (coef (-σ bb) x * (coef (σ aa) x * h2 true false x + coef (-σ aa) x * h2 false false x) +
      g false x * dcoef (-σ bb) aa x)
    (coef (σ bb) y * (coef (σ aa) y * h2 true true y + coef (-σ aa) y * h2 false true y) +
      g true y * dcoef (σ bb) aa y)
    (coef (-σ bb) y * (coef (σ aa) y * h2 true false y + coef (-σ aa) y * h2 false false y) +
      g false y * dcoef (-σ bb) aa y)
  have e : 2 * ((8*K^2*P*Zr + 64*G*K*κ + 2*κ*HΨ + 8*Real.sqrt 2*G*K*κ) * zDist x y ^ β) =
      (16*K^2*P*Zr + 4*κ*HΨ + (128 + 16*Real.sqrt 2)*G*K*κ) * zDist x y ^ β := by ring
  linarith

end CriticalCollapse.Gc226
