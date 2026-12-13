module

public import CriticalCollapse.Proofs.Gc217.ConeInverse
public import CriticalCollapse.Proofs.Gc217.ConeDataPair
public import CriticalCollapse.Proofs.Gc217.PsiThird

@[expose] public section

/-!
# CTX-GC(c), level one: `‖d^cn‖_{𝒴¹} ≤ C(K)(1 + ‖d‖_{𝒴¹})`

Source: L.689-690 (statement), L.700 (re-chaining),
L.705-707 (steps 5-6). Carriers: the `Ctx202.modelConeData` (`d = φ(u₁,u₁+·)`),
`Ctx202.cnConeData` (`d^cn`), `Ctx202.cnConeLength`, `Ctx202.coneYOneSize` (the source sum
`𝒴¹` size with within-interval derivatives and extended suprema).
-/

namespace CriticalCollapse.Gc217

open Set ZClass CtxGs187 Ctx202 CtxSmall3 CentreExt CextO2 BdBondi Loc4 Loc4b DoubleNull
open scoped ENNReal

/-- CTX-GC, clause (c), first bullet: in the §2.7
model-gauge setting (development, (K) on the region `Δ(0,a)`), for every centre triangle
`Δ(u₁,u₁+ℓ)`, `0 < ℓ ≤ 1`, in the region, the vertex-cone datum `d = φ(u₁,·)` and its
centre-normalised version `d^cn = d ∘ Ψ⁻¹` satisfy `‖d^cn‖_{𝒴¹} ≤ C(K)(1 + ‖d‖_{𝒴¹})`
(`𝒴¹` with exponent `α`, weight `x^{1/2}`, on `[0,ℓ]` resp. `[0,Ψ(u₁+ℓ)−u₁]`). The constant
depends only on `(K,a,|Λ|)` and is fixed before the fields and the triangle. Extended norms:
no finiteness premise. -/
theorem ctxGc_coneData_levelOne (K a L α : ℝ) (hK : 0 < K) (hα : 1/2 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Λ R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ) (u₁ ℓ : ℝ),
      |Λ| = L → IsDevelopment 2 Λ R d D Ω r φ →
      LowerBounds K (lowerRegion a D) D Ω r φ →
      0 < ℓ → ℓ ≤ 1 → centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D →
      coneYOneSize α (cnConeLength r u₁ ℓ) (cnConeData r φ u₁ ℓ) ≤
        ENNReal.ofReal C * (1 + coneYOneSize α ℓ (modelConeData φ u₁)) := by
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = |geometryBound K a L| := ⟨_, rfl⟩
  have hG : 0 ≤ G := by rw [hGdef]; exact abs_nonneg _
  obtain ⟨Lq, hLq⟩ : ∃ Lq : ℝ, Lq = K^2/4*(2*G)*(K/2) := ⟨_, rfl⟩
  have hLq0 : 0 ≤ Lq := by rw [hLq]; positivity
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = (1+4*K)*((⌈2*K^2⌉₊ + 1 : ℕ) : ℝ)*(1+K/2)*(K/2) := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c2 : ℝ, c2 = (1+2*K)*Lq*(1+2*K) := ⟨_, rfl⟩
  have hc10 : 0 ≤ c1 := by rw [hc1]; positivity
  have hc20 : 0 ≤ c2 := by rw [hc2]; positivity
  have hC : 0 < 1 + K/2 + c1 + c2 := by positivity
  refine ⟨1 + K/2 + c1 + c2, hC, ?_⟩
  intro Λ R d D Ω r φ u₁ ℓ hL hdev hb hℓ hℓ1 hsub
  obtain ⟨hlen0, hlenle, hχ0, hmap, hdc, hχd, hqb, hqlip, hbi⟩ :=
    coneInverse_facts hdev hb hℓ hsub
  have hqlip' : ∀ x ∈ Icc 0 (cnConeLength r u₁ ℓ), ∀ y ∈ Icc 0 (cnConeLength r u₁ ℓ),
      |(derivWithin (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))
          (Function.invFunOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) (u₁+x)))⁻¹ -
        (derivWithin (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))
          (Function.invFunOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) (u₁+y)))⁻¹| ≤ Lq * |x-y| := by
    intro x hx y hy
    have := hqlip x hx y hy
    rwa [hL, ← hGdef, ← hLq] at this
  have hqb' : ∀ x ∈ Icc 0 (cnConeLength r u₁ ℓ),
      0 ≤ (derivWithin (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))
          (Function.invFunOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) (u₁+x)))⁻¹ ∧
      (derivWithin (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))
          (Function.invFunOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) (u₁+x)))⁻¹ ≤ K/2 :=
    fun x hx => ⟨(by positivity : (0:ℝ) ≤ (2*K)⁻¹).trans (hqb x hx).1, (hqb x hx).2⟩
  have hlenK : cnConeLength r u₁ ℓ ≤ 2*K := hlenle.trans (by nlinarith)
  -- model datum regularity and the chain rule
  have hs := hdev.2.2.2.2.2.1
  have hmD : MapsTo (fun x : ℝ => (u₁, u₁+x)) (Icc 0 ℓ) D := fun x hx =>
    (hsub (show (u₁, u₁+x) ∈ centreTriangle u₁ (u₁+ℓ) from
      ⟨le_rfl, by linarith [hx.1], by linarith [hx.2]⟩)).2.2.2
  have hdm : ContDiffOn ℝ 2 (modelConeData φ u₁) (Icc 0 ℓ) :=
    hs.2.2.2.2.1.comp (contDiffOn_const.prodMk (contDiffOn_const.add contDiffOn_id)) hmD
  have hchain : ∀ x ∈ Icc 0 (cnConeLength r u₁ ℓ),
      derivWithin (cnConeData r φ u₁ ℓ) (Icc 0 (cnConeLength r u₁ ℓ)) x =
        derivWithin (modelConeData φ u₁) (Icc 0 ℓ)
          (Function.invFunOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) (u₁+x) - u₁) *
        (derivWithin (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))
          (Function.invFunOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) (u₁+x)))⁻¹ := by
    intro x hx
    have hdmd := ((hdm.differentiableOn (by norm_num)) _ (hmap hx)).hasDerivWithinAt
    have hcomp := hdmd.comp x (hχd x hx) hmap
    have hcg := hcomp.congr (fun y hy => hdc y hy) (hdc x hx)
    exact hcg.derivWithin (uniqueDiffOn_Icc hlen0 x hx)
  have hCne : ENNReal.ofReal (1 + K/2 + c1 + c2) ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  by_cases hinf : coneYOneSize α ℓ (modelConeData φ u₁) = ⊤
  · rw [hinf]; simp [ENNReal.mul_top hCne]
  have hinf' := hinf
  unfold coneYOneSize at hinf'
  obtain ⟨⟨hs0, hs1⟩, hw⟩ := (ENNReal.add_ne_top.mp hinf') |>.imp_left ENNReal.add_ne_top.mp
  set sd := (supNorm1 (Icc 0 ℓ) (modelConeData φ u₁)).toReal with hsd
  set sd1 := (supNorm1 (Icc 0 ℓ) (derivWithin (modelConeData φ u₁) (Icc 0 ℓ))).toReal with hsd1
  set Wd := (coneWeightedSize 1 α ℓ (modelConeData φ u₁)).toReal with hWd
  have hsd0 : 0 ≤ sd := ENNReal.toReal_nonneg
  have hsd10 : 0 ≤ sd1 := ENNReal.toReal_nonneg
  have hWd0 : 0 ≤ Wd := ENNReal.toReal_nonneg
  have hfs : ∀ Y ∈ Icc 0 ℓ, |derivWithin (modelConeData φ u₁) (Icc 0 ℓ) Y| ≤ sd1 :=
    fun Y hY => abs_le_of_supNorm1 hs1 hY
  have hpair : ∀ X ∈ Ioc 0 ℓ, ∀ Y ∈ Icc 0 ℓ, 0 < |X-Y| → |X-Y| ≤ X/2 →
      X^(1/2:ℝ) * |derivWithin (modelConeData φ u₁) (Icc 0 ℓ) X -
        derivWithin (modelConeData φ u₁) (Icc 0 ℓ) Y| ≤ Wd * |X-Y|^α := by
    intro X hX Y hY h1 h2
    have hle : ENNReal.ofReal (X^(1/2:ℝ) * |iteratedDerivWithin 1 (modelConeData φ u₁) (Icc 0 ℓ) X -
        iteratedDerivWithin 1 (modelConeData φ u₁) (Icc 0 ℓ) Y| / |X-Y|^α) ≤
        coneWeightedSize 1 α ℓ (modelConeData φ u₁) := by
      unfold coneWeightedSize
      exact le_iSup₂_of_le X hX (le_iSup₂_of_le Y hY (le_iSup_of_le ⟨h1, h2⟩ le_rfl))
    have h3 := (ENNReal.ofReal_le_iff_le_toReal hw).mp hle
    rw [iteratedDerivWithin_one, div_le_iff₀ (Real.rpow_pos_of_pos h1 α)] at h3
    exact h3
  -- the three pieces
  have T0 : supNorm1 (Icc 0 (cnConeLength r u₁ ℓ)) (cnConeData r φ u₁ ℓ) ≤ ENNReal.ofReal sd :=
    supNorm1_le_of_bound fun x hx => by rw [hdc x hx]; exact abs_le_of_supNorm1 hs0 (hmap hx)
  have T1 : supNorm1 (Icc 0 (cnConeLength r u₁ ℓ))
      (derivWithin (cnConeData r φ u₁ ℓ) (Icc 0 (cnConeLength r u₁ ℓ))) ≤
      ENNReal.ofReal (K/2 * sd1) := by
    refine supNorm1_le_of_bound fun x hx => ?_
    rw [hchain x hx, abs_mul, abs_of_nonneg (hqb' x hx).1, mul_comm]
    exact mul_le_mul (hqb' x hx).2 (hfs _ (hmap hx)) (abs_nonneg _) (by positivity)
  have T2 : coneWeightedSize 1 α (cnConeLength r u₁ ℓ) (cnConeData r φ u₁ ℓ) ≤
      ENNReal.ofReal (c1*Wd + c2*sd1) := by
    unfold coneWeightedSize
    refine iSup₂_le fun x hx => iSup₂_le fun y hy => iSup_le fun hxy => ENNReal.ofReal_le_ofReal ?_
    have hxI : x ∈ Icc 0 (cnConeLength r u₁ ℓ) := ⟨hx.1.le, hx.2⟩
    rw [iteratedDerivWithin_one, hchain x hxI, hchain y hy,
      div_le_iff₀ (Real.rpow_pos_of_pos hxy.1 α)]
    have hh := coneData_weighted_pair (f := derivWithin (modelConeData φ u₁) (Icc 0 ℓ))
      (χt := fun x => Function.invFunOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) (u₁+x) - u₁)
      (q := fun x => (derivWithin (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))
          (Function.invFunOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) (u₁+x)))⁻¹)
      hK hWd0 hsd10 hLq0 (by linarith) hα1.le hlenK hpair hfs hmap hχ0 hbi hqb' hqlip'
      hx hy hxy.1 hxy.2
    rw [← hc1, ← hc2] at hh
    have he : (c1*Wd + c2*sd1) * |x-y|^α = (c1 * Wd + c2 * sd1) * |x-y|^α := rfl
    linarith
  have hsum : sd + K/2*sd1 + (c1*Wd + c2*sd1) ≤ (1 + K/2 + c1 + c2)*(1 + (sd + sd1 + Wd)) := by
    have e : (1 + K/2 + c1 + c2)*(1 + (sd + sd1 + Wd)) - (sd + K/2*sd1 + (c1*Wd + c2*sd1)) =
        1 + K/2 + c1 + c2 + sd1 + Wd + K/2*(sd + Wd) + c1*(sd + sd1) + c2*(sd + Wd) := by ring
    have h0 : 0 ≤ 1 + K/2 + c1 + c2 + sd1 + Wd + K/2*(sd + Wd) + c1*(sd + sd1) + c2*(sd + Wd) := by
      have := mul_nonneg hc10 (add_nonneg hsd0 hsd10)
      have := mul_nonneg hc20 (add_nonneg hsd0 hWd0)
      have : 0 ≤ K/2*(sd + Wd) := by positivity
      linarith
    linarith
  unfold coneYOneSize
  calc _ ≤ ENNReal.ofReal sd + ENNReal.ofReal (K/2 * sd1) + ENNReal.ofReal (c1*Wd + c2*sd1) :=
        add_le_add (add_le_add T0 T1) T2
    _ = ENNReal.ofReal (sd + K/2*sd1 + (c1*Wd + c2*sd1)) := by
        rw [ENNReal.ofReal_add (p := sd + K/2*sd1) (q := c1*Wd + c2*sd1) (by positivity)
          (by positivity), ENNReal.ofReal_add (p := sd) (q := K/2*sd1) hsd0 (by positivity)]
    _ ≤ ENNReal.ofReal ((1 + K/2 + c1 + c2)*(1 + (sd + sd1 + Wd))) := ENNReal.ofReal_le_ofReal hsum
    _ = _ := by
        rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add zero_le_one (by positivity),
          ENNReal.ofReal_one, ENNReal.ofReal_add (by positivity) hWd0,
          ENNReal.ofReal_add hsd0 hsd10, hsd, hsd1, hWd, ENNReal.ofReal_toReal hs0,
          ENNReal.ofReal_toReal hs1, ENNReal.ofReal_toReal hw]

end CriticalCollapse.Gc217
