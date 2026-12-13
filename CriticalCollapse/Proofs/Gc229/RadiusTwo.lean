module

public import CriticalCollapse.Proofs.Gc229.RadiusFirst

@[expose] public section

/-!
# CTX-GC(b), second bullet: second partials of the composed radius derivatives

Source: L.698-701. `Gc229.fieldSecond_core` for `f̄ = ∂_jr̄`
(`|∂²r̄| ≤ κ`, `|∂³r̄| ≤ T^cn`, `⟨∂³r̄⟩ ≤ Z₂^cn`).
-/

namespace CriticalCollapse.Gc229

open Set ZClass CtxGs187 Ctx202 CtxSmall3 CentreExt CextO2 BdBondi Loc4 Loc4b DoubleNull Gc217
  Gc226
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-GC(b), second partials of `g_j = (∂_jr̄)∘(Ψ×Ψ)`: in
the §2.7 setting, for a centre triangle `Δ(u₁,u₁+ℓ)`, `0 < ℓ ≤ 1`, in the region, with finite
`Z₂^cn` and `sup|Ψ‴|`, `|∂_c∂_ag_j| ≤ W₀` and `⟨∂_c∂_ag_j⟩ ≤ W₁` (explicit below). -/
theorem radiusSecond_facts {Λ R a K u₁ ℓ α G c : ℝ} {N : ℕ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hK : 0 < K) (ha : 0 ≤ a) (hα : 1/2 < α) (hα1 : α < 1)
    (hGdef : G = |geometryBound K a (|Λ|)|) (hcdef : c = (2*K)⁻¹) (hNc : 2 ≤ c^2*(N:ℝ))
    (hΛ : Λ < 0) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D)
    (hZ : zTwoCn α Ω r φ u₁ ℓ ≠ ⊤)
    (hP3 : supNorm1 (Icc u₁ (u₁+ℓ)) (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) ≠ ⊤) :
    let S := rhoTDomain (centreTriangle u₁ (u₁+ℓ))
    let Tc := topCn Ω r φ u₁ ℓ
    let Z2 := (zTwoCn α Ω r φ u₁ ℓ).toReal
    let P3 := (supNorm1 (Icc u₁ (u₁+ℓ))
      (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)))).toReal
    let κ := kappaWitness K G (|Λ|)
    let Cc := (c⁻¹)^(α-1/2) + Real.sqrt 2*(c⁻¹)^(1/2:ℝ)*N*(c⁻¹)^α
    let W0 := 2*(2*(2*K)^2*Tc + κ*(2*G))
    let W1 := 2*(2*(2*K)*((2*K)*(Cc*Z2) + 16*G*Tc) + 2*(2*K)*(16*G)*Tc +
        (κ*(8*P3) + 8*Real.sqrt 2*K*Tc*(2*G)))
    ∀ j c' a' : Bool,
      (∀ x ∈ S, |pd S c' (pd S a' (pd (rhoTDomain (cnNullDomain r u₁ ℓ)) j (cnTriple Ω r φ u₁ ℓ).1 ∘ diagonalGaugeRhoT (coneGauge r u₁ ℓ))) x| ≤ W0) ∧
      zSemi α S (pd S c' (pd S a' (pd (rhoTDomain (cnNullDomain r u₁ ℓ)) j (cnTriple Ω r φ u₁ ℓ).1 ∘ diagonalGaugeRhoT (coneGauge r u₁ ℓ)))) ≤ ENNReal.ofReal W1 := by
  intro S Tc Z2 P3 κ Cc W0 W1
  have hFS := fun fb : ℝ × ℝ → ℝ => fieldSecond_core (N := N) (u₁ := u₁) (ℓ := ℓ) (Ω := Ω)
    (r := r) (φ := φ) (fb := fb) (M1 := κ) (M2 := Tc) (N2 := Z2) hK hα hα1 hGdef hcdef hNc
    hΛ hdev hb hℓ hℓ1 hsub (hP3 := hP3)
  subst hGdef hcdef
  set G := |geometryBound K a (|Λ|)| with hGdef
  have hG : 0 ≤ G := abs_nonneg _
  set Q := centreTriangle u₁ (u₁+ℓ) with hQdef
  set T := rhoTDomain (cnNullDomain r u₁ ℓ) with hTdef
  set Ψ := coneGauge r u₁ ℓ with hΨdef
  set I := Icc u₁ (u₁+ℓ) with hIdef
  have hZr : 0 ≤ Z2 := ENNReal.toReal_nonneg
  have hcb : u₁ < u₁+ℓ := by linarith
  obtain ⟨hlen, htri, -, hclass⟩ := ctxGc_normalizedClass hΛ hdev hℓ hsub
  have hE : T = deltaJ u₁ (cnConeLength r u₁ ℓ) := by
    rw [hTdef, htri]
    exact C3Gauge.loc4Gauge_deltaJ _ _
  have hT : UniqueDiffOn ℝ T := by rw [hE]; exact uniqueDiffOn_deltaJ u₁ hlen
  have hTconv : Convex ℝ T := by rw [hE]; exact convex_deltaJ _ _
  set rb := (cnTriple Ω r φ u₁ ℓ).1 with hrbdef
  have hrbC : ContDiffOn ℝ 3 rb T := by rw [hE]; exact hclass.1
  have hTc : IsCompact T := by rw [hE]; exact isCompact_deltaJ _ _
  have hrb1C : ∀ j : Bool, ContDiffOn ℝ 2 (pd T j rb) T := fun j => GC3.pd_contDiffOn hT hrbC j
  have hkap := ctxGc_normalizedKappa ha hdev hb hℓ hsub
  have hκ0 : 0 ≤ κ := le_trans zero_le_one hkap.1
  have hTc3 : fieldOrderNorm 3 T rb ≤ Tc := by
    have h2 := fieldOrderNorm_nonneg 2 T (cnTriple Ω r φ u₁ ℓ).2.1
    have h3 := fieldOrderNorm_nonneg 2 T (cnTriple Ω r φ u₁ ℓ).2.2
    change fieldOrderNorm 3 T rb ≤ Loc4Tame157.topTripleNorm 2 T (cnTriple Ω r φ u₁ ℓ)
    unfold Loc4Tame157.topTripleNorm
    linarith
  have hTc0 : 0 ≤ Tc := (fieldOrderNorm_nonneg 3 T rb).trans hTc3
  have hr2 : ∀ i j : Bool, ∀ z ∈ T, |pd T i (pd T j rb) z| ≤ κ :=
    fun i j z hz => hkap.2.2.2.2.2.1 i j z hz
  have hr3 : ∀ i j k : Bool, ∀ z ∈ T, |pd T i (pd T j (pd T k rb)) z| ≤ Tc :=
    fun i j k z hz => (third_pd_le_orderNorm hTc hT hrbC i j k hz).trans hTc3
  have hzT : ∀ j i k : Bool, zSemi α T (pd T i (pd T k (pd T j rb))) ≤ ENNReal.ofReal Z2 := by
    intro j i k
    have hw := Znorm186.word_zSemi_le_zTop T α [j, k, i] rb
    have hfl : Flat.flatWordDerivative T [j, k, i] rb = pd T i (pd T k (pd T j rb)) := by
      cases i <;> cases j <;> cases k <;> rfl
    rw [hfl] at hw
    have h1 : ReadyD179.zTop [j, k, i].length α T rb ≤ zTwoCn α Ω r φ u₁ ℓ := by
      unfold zTwoCn CtxSmall.levelTwoSize
      rw [← Znorm186.weightedSize_eq_zTop] at *
      exact le_self_add.trans le_self_add
    have e : ENNReal.ofReal Z2 = zTwoCn α Ω r φ u₁ ℓ := ENNReal.ofReal_toReal hZ
    rw [e]
    exact hw.trans h1
  have hSec : ∀ j : Bool, ∀ c' a' : Bool,
      (∀ x ∈ S, |pd S c' (pd S a' (pd T j rb ∘ diagonalGaugeRhoT Ψ)) x| ≤ W0) ∧
      zSemi α S (pd S c' (pd S a' (pd T j rb ∘ diagonalGaugeRhoT Ψ))) ≤ ENNReal.ofReal W1 := by
    intro j c' a'
    have h := hFS (pd T j rb) hκ0 hTc0 hZr (hrb1C j) (fun j' z hz => hr2 j' j z hz)
      (fun i j' z hz => hr3 i j' j z hz) (fun i j' => hzT j i j') c' a'
    exact h
  exact hSec

end CriticalCollapse.Gc229
