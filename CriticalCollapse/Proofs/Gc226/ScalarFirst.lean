module

public import CriticalCollapse.Proofs.Gc226.DiagonalChain
public import CriticalCollapse.Proofs.Cext206.GaugePairs
public import CriticalCollapse.Proofs.Ctx202.GaugeChains
public import CriticalCollapse.Proofs.Gc217.GcA
public import CriticalCollapse.Proofs.C3Ab3Full.FieldBridge
public import CriticalCollapse.Proofs.ReadyD179.Ops
public import CriticalCollapse.Proofs.Znorm186.JetNorm
public import CriticalCollapse.Proofs.Znorm186.WordSizes

@[expose] public section

/-!
# CTX-GC(b), scalar first-order part of `top₁`

Source: L.687-688 (statement (b)), L.698-701 (proof steps 1-3:
chain rule for `φ = φ̄∘(Ψ×Ψ)`, re-chaining of weighted pairs in `⌈c^{-2}⌉` steps (C3X-GC),
products with `Ψ′` via C3X-Z2 and Lipschitz factors via C3X-Z1). This file proves the
`⟨∂φ⟩` part of `top₁ ≤ C(K)(1 + Z₁^cn + [Ψ″]_β)` (it needs no `[Ψ″]_β`).
-/

namespace CriticalCollapse.Gc226

open Set ZClass CtxGs187 Ctx202 CtxSmall3 CentreExt CextO2 BdBondi Loc4 Loc4b DoubleNull Gc217
open scoped ENNReal

/-- CTX-GC(b) (C3X-Z1), Lipschitz factors: on a set of diameter
`≤ 2` inside `{ρ ≤ 1}`, an `L`-Lipschitz function has `⟨f⟩ = [f]_β + [f]_w ≤ 2L + 2L`. -/
theorem zSemi_le_of_lipschitz {α L : ℝ} {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hα : 1/2 ≤ α) (hα1 : α ≤ 1) (hL : 0 ≤ L) (hρ : ∀ x ∈ S, x.1 ≤ 1)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, zDist x y ≤ 2)
    (hlip : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ L * zDist x y) :
    zSemi α S f ≤ ENNReal.ofReal (2*L) + ENNReal.ofReal (2*L) := by
  have key : ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 → ∀ x ∈ S, ∀ y ∈ S, 0 < zDist x y →
      |f x - f y| / zDist x y ^ γ ≤ 2*L := by
    intro γ hγ0 hγ1 x hx y hy hd
    have hpow : zDist x y ^ (1-γ) ≤ 2 := by
      calc zDist x y ^ (1-γ) ≤ 2 ^ (1-γ) :=
            Real.rpow_le_rpow hd.le (hdiam x hx y hy) (by linarith)
        _ ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    have hdg : 0 < zDist x y ^ γ := Real.rpow_pos_of_pos hd γ
    rw [div_le_iff₀ hdg]
    calc |f x - f y| ≤ L * zDist x y := hlip x hx y hy
      _ = L * zDist x y ^ (1-γ) * zDist x y ^ γ := by
          rw [mul_assoc, ← Real.rpow_add hd]; simp
      _ ≤ 2*L * zDist x y ^ γ := by
          apply mul_le_mul_of_nonneg_right _ hdg.le
          nlinarith
  unfold zSemi
  apply add_le_add
  · unfold holderSemi
    refine iSup₂_le fun x hx => iSup₂_le fun y hy => iSup_le fun hne => ?_
    exact ENNReal.ofReal_le_ofReal
      (key (α-1/2) (by linarith) (by linarith) x hx y hy (zDist_pos hne))
  · unfold weightedSemi
    refine iSup₂_le fun x hx => iSup₂_le fun y hy => iSup_le fun hd => ?_
    apply ENNReal.ofReal_le_ofReal
    have hx0 : 0 ≤ x.1 := by linarith [hd.1, hd.2]
    have hw : x.1 ^ (1/2:ℝ) ≤ 1 := Real.rpow_le_one hx0 (hρ x hx) (by norm_num)
    have hk := key α (by linarith) hα1 x hx y hy hd.1
    have hq : 0 ≤ |f x - f y| / zDist x y ^ α :=
      div_nonneg (abs_nonneg _) (Real.rpow_nonneg hd.1.le _)
    calc x.1 ^ (1/2:ℝ) * |f x - f y| / zDist x y ^ α
        = x.1 ^ (1/2:ℝ) * (|f x - f y| / zDist x y ^ α) := by ring
      _ ≤ 1 * (2*L) := mul_le_mul hw hk hq zero_le_one
      _ = 2*L := one_mul _

/-- CTX-GC(b), coordinate bound: each coordinate difference is at
most the Euclidean distance. -/
theorem abs_sub_le_zDist (x y : ℝ × ℝ) : |x.1 - y.1| ≤ zDist x y ∧ |x.2 - y.2| ≤ zDist x y := by
  unfold zDist
  constructor
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x.2 - y.2)])
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x.1 - y.1)])

/-- CTX-GC(b), scalar first-order step on one triangle: in
the §2.7 setting (development, `Λ < 0`, `0 ≤ a`, (K) on the region), for a centre triangle
`Δ(u₁,u₁+ℓ)`, `0 < ℓ ≤ 1`, in the region, with finite `Z₁^cn`, every first `(ρ,t)` partial of the
model scalar satisfies `⟨∂φ⟩ ≤ 2(2K·C_c·Z₁^cn + 16Gκ)`, where `C_c` is the re-chaining
constant of `Cext206.Gauge3.ctxGc_zSemi_diagonal_comp` for `c = (2K)⁻¹`,
`G = |geometryBound K a |Λ||` and `κ = kappaWitness K G |Λ|` (step 0). -/
theorem scalarFirst_core {Λ R a K u₁ ℓ α G c : ℝ} {N : ℕ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hK : 0 < K) (ha : 0 ≤ a) (hα : 1/2 < α) (hα1 : α < 1)
    (hGdef : G = |geometryBound K a (|Λ|)|) (hcdef : c = (2*K)⁻¹) (hNc : 2 ≤ c^2*(N:ℝ))
    (hΛ : Λ < 0) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D)
    (hZ : zOneCn α Ω r φ u₁ ℓ ≠ ⊤) (bb : Bool) :
    zSemi α (rhoTDomain (centreTriangle u₁ (u₁+ℓ)))
        (pd (rhoTDomain (centreTriangle u₁ (u₁+ℓ))) bb (pullbackRhoT φ)) ≤
      ENNReal.ofReal (2*(2*K*((c⁻¹)^(α-1/2) + Real.sqrt 2*(c⁻¹)^(1/2:ℝ)*N*(c⁻¹)^α)*
        (zOneCn α Ω r φ u₁ ℓ).toReal + 16*G*kappaWitness K G (|Λ|))) := by
  subst hGdef hcdef
  set G := |geometryBound K a (|Λ|)| with hGdef
  have hG : 0 ≤ G := abs_nonneg _
  set Q := centreTriangle u₁ (u₁+ℓ) with hQdef
  set S := rhoTDomain Q with hSdef
  set T := rhoTDomain (cnNullDomain r u₁ ℓ) with hTdef
  set Ψ := coneGauge r u₁ ℓ with hΨdef
  set I := Icc u₁ (u₁+ℓ) with hIdef
  set Zr := (zOneCn α Ω r φ u₁ ℓ).toReal with hZrdef
  have hZr : 0 ≤ Zr := ENNReal.toReal_nonneg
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
  have hconv : Convex ℝ S := GC3.rhoTDomain_convex (convex_centreTriangle _ _)
  have hbox : Q ⊆ I ×ˢ I := fun p hp => ⟨⟨hp.1,hp.2.1.trans hp.2.2⟩,⟨hp.1.trans hp.2.1,hp.2.2⟩⟩
  obtain ⟨hcoord, hρ, hmap⟩ := GC3.setting_facts (G := Ψ) (D := cnNullDomain r u₁ ℓ) hbox rfl
    (fun p hp => hp.2.1)
  obtain ⟨hlen, htri, -, hclass⟩ := ctxGc_normalizedClass hΛ hdev hℓ hsub
  have hE : T = deltaJ u₁ (cnConeLength r u₁ ℓ) := by
    rw [hTdef, htri]
    exact C3Gauge.loc4Gauge_deltaJ _ _
  set φb := (cnTriple Ω r φ u₁ ℓ).2.2 with hφbdef
  have hφb : DifferentiableOn ℝ φb T := by
    rw [hE]; exact hclass.2.2.1.differentiableOn (by norm_num)
  -- field law and chain rule
  have hlaw : EqOn (pullbackRhoT φ) (φb ∘ diagonalGaugeRhoT Ψ) S := by
    intro q hq
    exact c3xGC_pullback_field (f := cnField r u₁ ℓ φ)
      (fun p hp => ctxGc_field_chain hgd.strictMonoOn.injOn hp) hq
  have hGd : DifferentiableOn ℝ Ψ I := hΨc.differentiableOn (by norm_num)
  have hchain := diagonal_pd_comp hS hGd hcoord hmap hφb bb
  set σ : ℝ := if bb = true then 1 else -1 with hσ
  have hσ1 : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
  set A : ℝ × ℝ → ℝ := fun q => (derivWithin Ψ I (q.2 + q.1) + σ * derivWithin Ψ I (q.2 - q.1)) / 2
  set B : ℝ × ℝ → ℝ := fun q => (derivWithin Ψ I (q.2 + q.1) - σ * derivWithin Ψ I (q.2 - q.1)) / 2
  set g₁ : ℝ × ℝ → ℝ := pd T true φb ∘ diagonalGaugeRhoT Ψ
  set g₂ : ℝ × ℝ → ℝ := pd T false φb ∘ diagonalGaugeRhoT Ψ
  have heq : EqOn (pd S bb (pullbackRhoT φ)) (fun q => A q * g₁ q + B q * g₂ q) S := by
    intro q hq
    rw [GC3.pd_congr hlaw bb hq, hchain hq]
    rfl
  rw [C3Ab3Full.zSemi_congr heq]
  -- the coefficient bounds
  have hΨ1d : ∀ t ∈ I, HasDerivWithinAt (derivWithin Ψ I) (derivWithin (derivWithin Ψ I) I t) I t := by
    intro t ht
    have hh := jet_hasDeriv hcb hΨc (j := 1) (by norm_num) ht
    simpa only [iteratedDerivWithin_one, iteratedDerivWithin_succ, iteratedDerivWithin_zero] using hh
  have hlipΨ : ∀ x ∈ I, ∀ y ∈ I, |derivWithin Ψ I x - derivWithin Ψ I y| ≤ 2*G*|x-y| :=
    fun x hx y hy => lipschitz_of_deriv_bound hΨ1d (fun t ht => (hd2 t ht).2) hx hy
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
  have hcoefLip : ∀ s : ℝ, |s| = 1 → ∀ x ∈ S, ∀ y ∈ S,
      |(derivWithin Ψ I (x.2 + x.1) + s * derivWithin Ψ I (x.2 - x.1)) / 2 -
        (derivWithin Ψ I (y.2 + y.1) + s * derivWithin Ψ I (y.2 - y.1)) / 2| ≤ 4*G * zDist x y := by
    intro s hs x hx y hy
    have hxy := abs_sub_le_zDist x y
    have hv := hlipΨ _ (hcoord x hx).2 _ (hcoord y hy).2
    have hu := hlipΨ _ (hcoord x hx).1 _ (hcoord y hy).1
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
    have h4 : 2*G*|x.2 + x.1 - (y.2 + y.1)| ≤ 2*G*(2*zDist x y) := mul_le_mul_of_nonneg_left hdv (by positivity)
    have h5 : 2*G*|x.2 - x.1 - (y.2 - y.1)| ≤ 2*G*(2*zDist x y) := mul_le_mul_of_nonneg_left hdu (by positivity)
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
  have hAsup : supNorm S A ≤ ENNReal.ofReal (2*K) :=
    iSup₂_le fun x hx => ENNReal.ofReal_le_ofReal (hcoefSup σ hσ1 x hx)
  have hBsup : supNorm S B ≤ ENNReal.ofReal (2*K) := by
    refine iSup₂_le fun x hx => ENNReal.ofReal_le_ofReal ?_
    have h := hcoefSup (-σ) hσm x hx
    simpa only [neg_mul, ← sub_eq_add_neg] using h
  have hAz : zSemi α S A ≤ ENNReal.ofReal (2*(4*G)) + ENNReal.ofReal (2*(4*G)) :=
    zSemi_le_of_lipschitz hα.le hα1.le (by positivity) hρ1 hdiam (hcoefLip σ hσ1)
  have hBz : zSemi α S B ≤ ENNReal.ofReal (2*(4*G)) + ENNReal.ofReal (2*(4*G)) := by
    refine zSemi_le_of_lipschitz hα.le hα1.le (by positivity) hρ1 hdiam ?_
    intro x hx y hy
    have h := hcoefLip (-σ) hσm x hx y hy
    simpa only [neg_mul, ← sub_eq_add_neg] using h
  -- the composed derivative factors
  have hkap := ctxGc_normalizedKappa ha hdev hb hℓ hsub
  have hgsup : ∀ j : Bool, supNorm S (pd T j φb ∘ diagonalGaugeRhoT Ψ) ≤ ENNReal.ofReal κ := by
    intro j
    refine iSup₂_le fun x hx => ENNReal.ofReal_le_ofReal ?_
    exact hkap.2.2.2.2.2.2.2.1 j _ (hmap hx)
  have hzT : ∀ j : Bool, zSemi α T (pd T j φb) ≤ zOneCn α Ω r φ u₁ ℓ := by
    intro j
    have hw := Znorm186.word_zSemi_le_zTop T α [j] φb
    have hfl : Flat.flatWordDerivative T [j] φb = pd T j φb := by cases j <;> rfl
    rw [hfl] at hw
    have h1 : ReadyD179.zTop [j].length α T φb ≤ zOneCn α Ω r φ u₁ ℓ := by
      unfold zOneCn CtxSmall.levelOneSize
      rw [← Znorm186.weightedSize_eq_zTop] at *
      exact le_add_self
    exact hw.trans h1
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
  set Cc := (((2*K)⁻¹)⁻¹)^(α-1/2) + Real.sqrt 2*(((2*K)⁻¹)⁻¹)^(1/2:ℝ)*N*(((2*K)⁻¹)⁻¹)^α with hCc
  have hCc0 : 0 ≤ Cc := by positivity
  have hgz : ∀ j : Bool, zSemi α S (pd T j φb ∘ diagonalGaugeRhoT Ψ) ≤ ENNReal.ofReal (Cc*Zr) := by
    intro j
    have hfin : zSemi α T (pd T j φb) < ⊤ := (hzT j).trans_lt (lt_top_iff_ne_top.mpr hZ)
    have h := Cext206.Gauge3.ctxGc_zSemi_diagonal_comp hc0p hα.le hgd hcI hconv hcoord hρ N
      (by rw [hc0]; exact hNc) hmap hfin
    rw [hc0] at h
    have hH : (holderSemi (α-1/2) T (pd T j φb)).toReal ≤ Zr := by
      apply ENNReal.toReal_mono hZ
      exact le_self_add.trans (hzT j)
    have hW : (weightedSemi α T (pd T j φb)).toReal ≤ Zr := by
      apply ENNReal.toReal_mono hZ
      exact le_add_self.trans (hzT j)
    refine h.trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
      (mul_nonneg (by positivity) ENNReal.toReal_nonneg)]
    apply ENNReal.ofReal_le_ofReal
    rw [hCc, add_mul]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left hH (by positivity)
    · exact mul_le_mul_of_nonneg_left hW (by positivity)
  have hκ0 : 0 ≤ κ := le_trans zero_le_one (hkap.1)
  have hX : 0 ≤ 2*K*Cc*Zr + 16*G*κ :=
    add_nonneg (mul_nonneg (mul_nonneg (by positivity) hCc0) hZr) (mul_nonneg (by linarith) hκ0)
  -- products
  have hprod : ∀ (F : ℝ × ℝ → ℝ) (j : Bool), supNorm S F ≤ ENNReal.ofReal (2*K) →
      zSemi α S F ≤ ENNReal.ofReal (2*(4*G)) + ENNReal.ofReal (2*(4*G)) →
      zSemi α S (fun q => F q * (pd T j φb ∘ diagonalGaugeRhoT Ψ) q) ≤
        ENNReal.ofReal (2*K*Cc*Zr + 16*G*κ) := by
    intro F j hFs hFz
    have hFz' : zSemi α S F ≤ ENNReal.ofReal (16*G) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hFz
      exact hFz.trans (ENNReal.ofReal_le_ofReal (by linarith))
    have hFn : zNorm α S F < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨hFs.trans_lt ENNReal.ofReal_lt_top, hFz'.trans_lt ENNReal.ofReal_lt_top⟩
    have hgn : zNorm α S (pd T j φb ∘ diagonalGaugeRhoT Ψ) < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨(hgsup j).trans_lt ENNReal.ofReal_lt_top,
        (hgz j).trans_lt ENNReal.ofReal_lt_top⟩
    have hm := (zSemi_mul_le α S F _ hFn hgn).1
    refine hm.trans ?_
    calc supNorm S F * zSemi α S (pd T j φb ∘ diagonalGaugeRhoT Ψ) +
          zSemi α S F * supNorm S (pd T j φb ∘ diagonalGaugeRhoT Ψ)
        ≤ ENNReal.ofReal (2*K) * ENNReal.ofReal (Cc*Zr) + ENNReal.ofReal (16*G) * ENNReal.ofReal κ :=
          add_le_add (mul_le_mul' hFs (hgz j)) (mul_le_mul' hFz' (hgsup j))
      _ = ENNReal.ofReal (2*K*Cc*Zr + 16*G*κ) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by linarith),
            ← ENNReal.ofReal_add (mul_nonneg (by positivity) (mul_nonneg hCc0 hZr))
              (mul_nonneg (by linarith) hκ0)]
          congr 1; ring
  calc zSemi α S (fun q => A q * g₁ q + B q * g₂ q)
      ≤ zSemi α S (fun q => A q * g₁ q) + zSemi α S (fun q => B q * g₂ q) :=
        ReadyD179.zSemi_add_le α S _ _
    _ ≤ ENNReal.ofReal (2*K*Cc*Zr + 16*G*κ) + ENNReal.ofReal (2*K*Cc*Zr + 16*G*κ) :=
        add_le_add (hprod A true hAsup hAz) (hprod B false hBsup hBz)
    _ = ENNReal.ofReal (2*(2*K*Cc*Zr + 16*G*κ)) := by
        rw [← ENNReal.ofReal_add hX hX]; congr 1; ring

/-- CTX-GC(b), scalar part of `top₁`: there is
`C > 0` depending only on `(K,a,|Λ|,α)` (fixed before the fields and the triangle) such that in
the §2.7 setting (development, `Λ < 0`, `0 ≤ a`, (K) on the region `Δ(0,a)`), for every centre
triangle `Δ(u₁,u₁+ℓ)`, `0 < ℓ ≤ 1`, in the region, both first `(ρ,t)` partials of the model
scalar satisfy `⟨∂φ⟩ ≤ C(1 + Z₁^cn)` (`Z₁^cn` the extended centre-normalised level-one size;
no finiteness premise). This is the `⟨∂φ⟩` summand of `top₁ ≤ C(K)(1 + Z₁^cn + [Ψ″]_β)`. -/
theorem ctxGc_b_scalarFirst (K a L α : ℝ) (hK : 0 < K) (ha : 0 ≤ a) (hα : 1/2 < α)
    (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Λ R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ) (u₁ ℓ : ℝ),
      Λ < 0 → |Λ| = L → IsDevelopment 2 Λ R d D Ω r φ →
      LowerBounds K (lowerRegion a D) D Ω r φ →
      0 < ℓ → ℓ ≤ 1 → centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D →
      ∀ b : Bool,
        zSemi α (rhoTDomain (centreTriangle u₁ (u₁+ℓ)))
            (pd (rhoTDomain (centreTriangle u₁ (u₁+ℓ))) b (pullbackRhoT φ)) ≤
          ENNReal.ofReal C * (1 + zOneCn α Ω r φ u₁ ℓ) := by
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = |geometryBound K a L| := ⟨_, rfl⟩
  have hG : 0 ≤ G := by rw [hGdef]; exact abs_nonneg _
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (2*K)⁻¹ := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcdef]; positivity
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌈8*K^2⌉₊ + 1 := ⟨_, rfl⟩
  have hNc : 2 ≤ c^2*(N:ℝ) := by
    have h1 : 8*K^2 ≤ (N:ℝ) := by
      rw [hNdef]; push_cast; linarith [Nat.le_ceil (8*K^2)]
    have h2 : c^2*(8*K^2) = 2 := by rw [hcdef]; field_simp; ring
    have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg c)
    linarith
  obtain ⟨Cc, hCc⟩ : ∃ Cc : ℝ, Cc = (c⁻¹)^(α-1/2) + Real.sqrt 2*(c⁻¹)^(1/2:ℝ)*N*(c⁻¹)^α :=
    ⟨_, rfl⟩
  have hCc0 : 0 ≤ Cc := by rw [hCc]; positivity
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = kappaWitness K G L := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκdef, kappaWitness]; exact zero_le_one.trans (le_max_left _ _)
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = 2*(2*K*Cc) + 2*(16*G*κ) + 1 := ⟨_, rfl⟩
  have hC : 0 < C := by rw [hCdef]; positivity
  refine ⟨C, hC, ?_⟩
  intro Λ R d D Ω r φ u₁ ℓ hΛ hL hdev hb hℓ hℓ1 hsub bb
  have hCne : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  by_cases hZ : zOneCn α Ω r φ u₁ ℓ = ⊤
  · rw [hZ]; simp [ENNReal.mul_top hCne]
  have hGΛ : G = |geometryBound K a (|Λ|)| := by rw [hL, hGdef]
  have h := scalarFirst_core hK ha hα hα1 hGΛ hcdef hNc hΛ hdev hb hℓ hℓ1 hsub hZ bb
  rw [← hCc, hL, ← hκdef] at h
  refine h.trans ?_
  have hZr : 0 ≤ (zOneCn α Ω r φ u₁ ℓ).toReal := ENNReal.toReal_nonneg
  have hR : ENNReal.ofReal C * (1 + zOneCn α Ω r φ u₁ ℓ) =
      ENNReal.ofReal (C * (1 + (zOneCn α Ω r φ u₁ ℓ).toReal)) := by
    rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add zero_le_one hZr, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal hZ]
  rw [hR]
  apply ENNReal.ofReal_le_ofReal
  rw [hCdef]
  generalize (zOneCn α Ω r φ u₁ ℓ).toReal = Zr at hZr ⊢
  have e : (2*(2*K*Cc) + 2*(16*G*κ) + 1) * (1 + Zr) - 2*(2*K*Cc*Zr + 16*G*κ) =
      2*(2*K*Cc) + 2*(16*G*κ)*Zr + 1 + Zr := by ring
  have h0 : 0 ≤ 2*(2*K*Cc) + 2*(16*G*κ)*Zr + 1 + Zr := by positivity
  linarith

end CriticalCollapse.Gc226
