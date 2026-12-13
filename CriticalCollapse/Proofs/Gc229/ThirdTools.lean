module

public import CriticalCollapse.Proofs.Gc229.OmegaSecond
public import CriticalCollapse.Proofs.C3Ab3Full.FieldBridge

@[expose] public section

/-!
# CTX-GC(b), second bullet: Hölder product tools for the third-order radius step

Source: L.698-701 (steps 3-4: products with `Ψ′, Ψ″` (C3X-Z2),
Lipschitz factors (C3X-Z1), the gauge term `r̄_v̄Ψ‴`).
-/

namespace CriticalCollapse.Gc229

open Set ZClass Gc226 Loc4b
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- : every ordered third within-domain partial of a `C³` field
on a compact domain is bounded by the exact-order-3 norm. -/
theorem third_pd_le_orderNorm {T : Set (ℝ × ℝ)} (hc : IsCompact T) (hS : UniqueDiffOn ℝ T)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f T) (i j k : Bool) {p : ℝ × ℝ} (hp : p ∈ T) :
    |pd T i (pd T j (pd T k f)) p| ≤ fieldOrderNorm 3 T f := by
  have key : ∀ d : Fin 3 → Fin 2,
      |Flat.flatWordDerivative T (C3Ab3Full.fieldWord d) f p| ≤ fieldOrderNorm 3 T f := by
    intro d
    rw [← C3Ab3Full.fieldPartial_eq_word hS hf 3 le_rfl d p hp]
    exact Loc4D3.abs_fieldPartial_le_orderNorm hc hS hf hp d
  have := key ![if i then 0 else 1, if j then 0 else 1, if k then 0 else 1]
  cases i <;> cases j <;> cases k <;> exact this

/-- C3X-Z2, product rule for the β-seminorm with real bounds:
`[FG]_β ≤ a₀b₁ + b₀a₁` when `|F| ≤ a₀`, `[F]_β ≤ a₁`, `|G| ≤ b₀`, `[G]_β ≤ b₁` on `S`. -/
theorem hmul_bound {β : ℝ} {S : Set (ℝ × ℝ)} {F G : ℝ × ℝ → ℝ} {a0 a1 b0 b1 : ℝ}
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1)
    (hF0 : ∀ x ∈ S, |F x| ≤ a0) (hF1 : holderSemi β S F ≤ ENNReal.ofReal a1)
    (hG0 : ∀ x ∈ S, |G x| ≤ b0) (hG1 : holderSemi β S G ≤ ENNReal.ofReal b1) :
    holderSemi β S (fun q => F q * G q) ≤ ENNReal.ofReal (a0 * b1 + b0 * a1) := by
  apply holderSemi_le_ofReal
  intro x hx y hy _
  have hF := abs_sub_le_holderSemi (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hF1) hx hy
  have hG := abs_sub_le_holderSemi (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hG1) hx hy
  have hw : 0 ≤ zDist x y ^ β := Real.rpow_nonneg (zDist_nonneg _ _) _
  have hF' : |F x - F y| ≤ a1 * zDist x y ^ β :=
    hF.trans (mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal ha1 hF1) hw)
  have hG' : |G x - G y| ≤ b1 * zDist x y ^ β :=
    hG.trans (mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal hb1 hG1) hw)
  exact abs_mul_sub_le (hF0 x hx) (hG0 y hy) hF' hG' ha0 hb0

/--: `[F + G]_β ≤ [F]_β + [G]_β` with real bounds. -/
theorem hadd_bound {β : ℝ} {S : Set (ℝ × ℝ)} {F G : ℝ × ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF : holderSemi β S F ≤ ENNReal.ofReal a) (hG : holderSemi β S G ≤ ENNReal.ofReal b) :
    holderSemi β S (fun q => F q + G q) ≤ ENNReal.ofReal (a + b) := by
  rw [ENNReal.ofReal_add ha hb]
  exact (ReadyD179.holderSemi_add_le F G).trans (add_le_add hF hG)

/--: `[f]_β ≤ ⟨f⟩`. -/
theorem holder_le_of_zSemi {α : ℝ} {S : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ} {a : ℝ}
    (h : zSemi α S F ≤ ENNReal.ofReal a) : holderSemi (α - 1/2) S F ≤ ENNReal.ofReal a :=
  le_self_add.trans h

/-- Graph node CTX-GC(b), assembly of one product `coef·g` at third order:
if `F = c·P + p_a·e_c + (g·d + e_a·p_c)` on `S` with sup/β-seminorm bounds
`(A₀,A₁)` for `c`, `(W₀,W₁)` for `P`, `(D₀,D₁)` for `p_a, p_c`, `(E₀,E₁)` for `e_a, e_c`,
`(M₀,M₁)` for `g`, `(P₀,P₁)` for `d`, then `|F| ≤ A₀W₀ + D₀E₀ + (M₀P₀ + E₀D₀)` and
`[F]_β ≤ (A₀W₁ + W₀A₁) + (D₀E₁ + E₀D₁) + ((M₀P₁ + P₀M₁) + (E₀D₁ + D₀E₁))`. -/
theorem third_piece_bound {β : ℝ} {S : Set (ℝ × ℝ)} {F c P pa pc ea ec g d : ℝ × ℝ → ℝ}
    {A0 A1 W0 W1 D0 D1 E0 E1 M0 M1 P0 P1 : ℝ}
    (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hW0 : 0 ≤ W0) (hW1 : 0 ≤ W1) (hD0 : 0 ≤ D0) (hD1 : 0 ≤ D1)
    (hE0 : 0 ≤ E0) (hE1 : 0 ≤ E1) (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1) (hP0 : 0 ≤ P0) (hP1 : 0 ≤ P1)
    (hF : EqOn F (fun q => c q * P q + pa q * ec q + (g q * d q + ea q * pc q)) S)
    (c0 : ∀ x ∈ S, |c x| ≤ A0) (c1 : holderSemi β S c ≤ ENNReal.ofReal A1)
    (P0' : ∀ x ∈ S, |P x| ≤ W0) (P1' : holderSemi β S P ≤ ENNReal.ofReal W1)
    (pa0 : ∀ x ∈ S, |pa x| ≤ D0) (pa1 : holderSemi β S pa ≤ ENNReal.ofReal D1)
    (pc0 : ∀ x ∈ S, |pc x| ≤ D0) (pc1 : holderSemi β S pc ≤ ENNReal.ofReal D1)
    (ea0 : ∀ x ∈ S, |ea x| ≤ E0) (ea1 : holderSemi β S ea ≤ ENNReal.ofReal E1)
    (ec0 : ∀ x ∈ S, |ec x| ≤ E0) (ec1 : holderSemi β S ec ≤ ENNReal.ofReal E1)
    (g0 : ∀ x ∈ S, |g x| ≤ M0) (g1 : holderSemi β S g ≤ ENNReal.ofReal M1)
    (d0 : ∀ x ∈ S, |d x| ≤ P0) (d1 : holderSemi β S d ≤ ENNReal.ofReal P1) :
    (∀ x ∈ S, |F x| ≤ A0*W0 + D0*E0 + (M0*P0 + E0*D0)) ∧
    holderSemi β S F ≤ ENNReal.ofReal ((A0*W1 + W0*A1) + (D0*E1 + E0*D1) +
      ((M0*P1 + P0*M1) + (E0*D1 + D0*E1))) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [hF hx]
    have k1 : |c x * P x| ≤ A0*W0 := by
      rw [abs_mul]; exact mul_le_mul (c0 x hx) (P0' x hx) (abs_nonneg _) hA0
    have k2 : |pa x * ec x| ≤ D0*E0 := by
      rw [abs_mul]; exact mul_le_mul (pa0 x hx) (ec0 x hx) (abs_nonneg _) hD0
    have k3 : |g x * d x| ≤ M0*P0 := by
      rw [abs_mul]; exact mul_le_mul (g0 x hx) (d0 x hx) (abs_nonneg _) hM0
    have k4 : |ea x * pc x| ≤ E0*D0 := by
      rw [abs_mul]; exact mul_le_mul (ea0 x hx) (pc0 x hx) (abs_nonneg _) hE0
    have a1 := abs_add_le (c x * P x) (pa x * ec x)
    have a2 := abs_add_le (g x * d x) (ea x * pc x)
    have a3 := abs_add_le (c x * P x + pa x * ec x) (g x * d x + ea x * pc x)
    linarith
  · rw [holderSemi_congr_on hF]
    have t1 := hmul_bound hA0 hA1 hW0 hW1 c0 c1 P0' P1'
    have t2 := hmul_bound hD0 hD1 hE0 hE1 pa0 pa1 ec0 ec1
    have t3 := hmul_bound hM0 hM1 hP0 hP1 g0 g1 d0 d1
    have t4 := hmul_bound hE0 hE1 hD0 hD1 ea0 ea1 pc0 pc1
    exact hadd_bound (by positivity) (by positivity) (hadd_bound (by positivity) (by positivity) t1 t2)
      (hadd_bound (by positivity) (by positivity) t3 t4)

/-- Graph node CTX-GC(b) (step 4), the `Ψ‴` coefficient: for `p₃` with
`|p₃| ≤ P₃` and `[p₃]_β ≤ H₃` on `I` and a `(ρ,t)` set `S` whose null coordinates lie in `I`,
`q ↦ (p₃(t+ρ) + s·σ·σ′·p₃(t−ρ))/2` (`|s| = 1`, `σ, σ′ = ∓1`) has sup `≤ P₃` and
β-seminorm `≤ 2H₃`. -/
theorem ddcoef_bounds {β : ℝ} {I : Set ℝ} {S : Set (ℝ × ℝ)} {p3 : ℝ → ℝ} {P3 H3 s : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hH3 : 0 ≤ H3) (hs : |s| = 1) (b b' : Bool)
    (hcoord : ∀ q ∈ S, q.2 - q.1 ∈ I ∧ q.2 + q.1 ∈ I)
    (hp0 : ∀ t ∈ I, |p3 t| ≤ P3) (hp1 : ∀ x ∈ I, ∀ y ∈ I, |p3 x - p3 y| ≤ H3 * |x - y| ^ β) :
    (∀ x ∈ S, |(p3 (x.2 + x.1) + (s * (if b then -1 else 1)) *
        ((if b' then -1 else 1) * p3 (x.2 - x.1))) / 2| ≤ P3) ∧
    holderSemi β S (fun q => (p3 (q.2 + q.1) + (s * (if b then -1 else 1)) *
        ((if b' then -1 else 1) * p3 (q.2 - q.1))) / 2) ≤ ENNReal.ofReal (2*H3) := by
  have hb1 : |(if b then (-1:ℝ) else 1)| = 1 := by cases b <;> simp
  have hb2 : |(if b' then (-1:ℝ) else 1)| = 1 := by cases b' <;> simp
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [abs_div, abs_two, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    have h3 := abs_add_le (p3 (x.2 + x.1))
      ((s * (if b then -1 else 1)) * ((if b' then -1 else 1) * p3 (x.2 - x.1)))
    rw [abs_mul, abs_mul, abs_mul, hs, hb1, hb2, one_mul, one_mul, one_mul] at h3
    have h4 := hp0 _ (hcoord x hx).2
    have h5 := hp0 _ (hcoord x hx).1
    linarith
  · apply holderSemi_le_ofReal
    intro x hx y hy _
    have hpow : ∀ s' : ℝ, |s'| = 1 → |(x.2 + s'*x.1) - (y.2 + s'*y.1)| ^ β ≤ 2 * zDist x y ^ β := by
      intro s' hs'
      have hxy := abs_sub_le_zDist x y
      have h1 : |(x.2 + s'*x.1) - (y.2 + s'*y.1)| ≤ 2 * zDist x y := by
        rw [show (x.2 + s'*x.1) - (y.2 + s'*y.1) = (x.2 - y.2) + s'*(x.1 - y.1) by ring]
        have := abs_add_le (x.2 - y.2) (s'*(x.1 - y.1))
        rw [abs_mul, hs', one_mul] at this
        linarith
      calc |(x.2 + s'*x.1) - (y.2 + s'*y.1)| ^ β ≤ (2 * zDist x y) ^ β :=
            Real.rpow_le_rpow (abs_nonneg _) h1 hβ0
        _ = 2^β * zDist x y ^ β := Real.mul_rpow (by norm_num) (zDist_nonneg _ _)
        _ ≤ 2 * zDist x y ^ β := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (zDist_nonneg _ _) _)
            calc (2:ℝ)^β ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ1
              _ = 2 := Real.rpow_one 2
    have hv := hpow 1 (by norm_num)
    have hu := hpow (-1) (by norm_num)
    simp only [one_mul, neg_mul, ← sub_eq_add_neg] at hv hu
    have k1 := hp1 _ (hcoord x hx).2 _ (hcoord y hy).2
    have k2 := hp1 _ (hcoord x hx).1 _ (hcoord y hy).1
    have e1 : (p3 (x.2 + x.1) + (s * (if b then -1 else 1)) * ((if b' then -1 else 1) * p3 (x.2 - x.1))) / 2 -
        (p3 (y.2 + y.1) + (s * (if b then -1 else 1)) * ((if b' then -1 else 1) * p3 (y.2 - y.1))) / 2 =
        ((p3 (x.2 + x.1) - p3 (y.2 + y.1)) +
          (s * (if b then -1 else 1)) * ((if b' then -1 else 1) * (p3 (x.2 - x.1) - p3 (y.2 - y.1)))) / 2 := by
      ring
    rw [e1, abs_div, abs_two, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    have h3 := abs_add_le (p3 (x.2 + x.1) - p3 (y.2 + y.1))
      ((s * (if b then -1 else 1)) * ((if b' then -1 else 1) * (p3 (x.2 - x.1) - p3 (y.2 - y.1))))
    rw [abs_mul, abs_mul, abs_mul, hs, hb1, hb2, one_mul, one_mul, one_mul] at h3
    have m1 := mul_le_mul_of_nonneg_left hv hH3
    have m2 := mul_le_mul_of_nonneg_left hu hH3
    nlinarith

end CriticalCollapse.Gc229
