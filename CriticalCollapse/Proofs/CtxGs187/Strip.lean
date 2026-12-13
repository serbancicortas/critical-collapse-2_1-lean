module

public import CriticalCollapse.Proofs.CtxGs187.OneEdges
public import CriticalCollapse.Proofs.CtxGs187.StripTwo

@[expose] public section

namespace CriticalCollapse.CtxGs187

open Set CentreExt CextO CextO2 CtxHol ZClass BdBondi
open scoped ENNReal

/-- Graph node CTX-STRIP, level `ℓ = 1`: in the §2.7 model-gauge setting,
`top₁(B_far) ≤ C_S^{(1)}(ε,K)(1 + M + 𝒯₁(τ-ε))`, the constant fixed by `(K,M,a,|Λ|,ε,α)` before
`Λ, R, τ`, the data and the fields. -/
theorem ctxStrip_levelOne (K M a L ε α : ℝ)
    (hK : 0 < K) (hM : 0 ≤ M) (ha : 0 < a) (hε : 0 < ε) (_hεa : ε ≤ a/3)
    (hα0 : 1/2 < α) (hα1 : α < 1) :
    ∃ C_S : ℝ, 0 < C_S ∧
    ∀ (Λ R τ : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
      |Λ| = L → a ≤ 2*R → 3*ε < τ → τ < a →
      IsDevelopment 2 Λ R d D Ω2 r φ →
      YClass.MemY α R d → YClass.yNorm α R d ≤ M →
      centreTriangle 0 a \ {(a,a)} ⊆ D →
      LowerBounds K (lowerRegion a D) D Ω2 r φ →
      modelTopOne α (farBand ε τ) Ω2 r φ ≤
        ENNReal.ofReal C_S * (1 + ENNReal.ofReal M + truncatedTopOne α (τ-ε) Ω2 r φ) := by
  obtain ⟨C₁, _C₂, hC₁, _hC₂, hH⟩ := ctxStrip_farHol K a L ε hK ha.le hε
  let F := 1+Real.sqrt (2*a)+Real.sqrt a
  have hF : 0 ≤ F := by positivity
  let P := (2*ε)^(1-(α-1/2))
  let c0 := 4*(ε/2)^(-α)*K + K^2*P
  let cM := (2*ε)^(1-α)/4 + a*K*P/2
  let cC := (ε/2)^(-(1/2:ℝ)) + 2
  have hP : 0 ≤ P := by positivity
  have hc0 : 0 ≤ c0 := by positivity
  have hcM : 0 ≤ cM := by positivity
  have hcC : 0 ≤ cC := by positivity
  let B := c0 + cM + cC
  have hB : 0 ≤ B := by positivity
  refine ⟨F*C₁*(1+B) + 1, by positivity, ?_⟩
  intro Λ R τ d D Ω2 r φ hL haR hτε hτa hdev hd hNorm hfill hb
  have hpos : ENNReal.ofReal (F*C₁*(1+B) + 1) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  by_cases hfin : truncatedTopOne α (τ-ε) Ω2 r φ = ⊤
  · rw [hfin, add_top, ENNReal.mul_top hpos]
    exact le_top
  let C := (truncatedTopOne α (τ-ε) Ω2 r φ).toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have he : ENNReal.ofReal C = truncatedTopOne α (τ-ε) Ω2 r φ := ENNReal.ofReal_toReal hfin
  have hEdge := ctxStrip_farEdgeOne hdev hfill hb hd hNorm hα0 hα1 hM hC hε hτε hτa haR he.symm.le
  have hE : ((ε/2)^(-(1/2:ℝ))*C + 4*(ε/2)^(-α)*K) + M/4*(2*ε)^(1-α) + C +
      (K^2+a*K*M/2)*(2*ε)^(1-(α-1/2)) + C + 0 ≤ B*(1+M+C) := by
    have hexp : ((ε/2)^(-(1/2:ℝ))*C + 4*(ε/2)^(-α)*K) + M/4*(2*ε)^(1-α) + C +
        (K^2+a*K*M/2)*(2*ε)^(1-(α-1/2)) + C + 0 = c0 + cM*M + cC*C := by
      simp only [c0, cM, cC, P]; ring
    rw [hexp]
    simp only [B]
    nlinarith [mul_nonneg hc0 hM, mul_nonneg hc0 hC, mul_nonneg hcM hC, mul_nonneg hcC hM]
  have hE1 : 1 + (((ε/2)^(-(1/2:ℝ))*C + 4*(ε/2)^(-α)*K) + M/4*(2*ε)^(1-α) + C +
      (K^2+a*K*M/2)*(2*ε)^(1-(α-1/2)) + C + 0) ≤ (1+B)*(1+M+C) := by
    nlinarith [mul_nonneg hB hM, mul_nonneg hB hC]
  have hτ0 : (0:ℝ) < τ-3*ε := by linarith
  have hbridge := topOne_le_hol (Q := farBand ε τ) (Ω2 := Ω2) (r := r) (φ := φ) (α := α)
    (fun _ hx _ hy => ctxStrip_farChart_diameter ha.le hε.le hτa.le hx hy)
    (fun _ hx => (ctxStrip_farChart_bounds ha.le hε.le hτa.le hx).2.1)
  have hhol := (hH Λ R α τ d D Ω2 r φ hL hα0 hα1 hτε hτa hdev hfill hb).1
  calc modelTopOne α (farBand ε τ) Ω2 r φ
      ≤ ENNReal.ofReal F * interiorHolder 1 α (farBand ε τ) Ω2 r φ := hbridge
    _ ≤ ENNReal.ofReal F * (ENNReal.ofReal C₁ * (1 + edgeOne α 0 (τ-3*ε) (τ-2*ε) τ Ω2 r φ)) := by
        gcongr
    _ ≤ ENNReal.ofReal F * (ENNReal.ofReal C₁ * ENNReal.ofReal ((1+B)*(1+M+C))) := by
        gcongr
        refine (add_le_add le_rfl hEdge).trans ?_
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
        exact ENNReal.ofReal_le_ofReal hE1
    _ = ENNReal.ofReal (F*C₁*(1+B)) * ENNReal.ofReal (1+M+C) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hF,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (F*C₁*(1+B) + 1) * ENNReal.ofReal (1+M+C) := by
        gcongr; linarith
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) hC, ENNReal.ofReal_add zero_le_one hM,
          ENNReal.ofReal_one, he]

/-- Graph node CTX-STRIP (= GT-CT-STRIP at fixed `ε`): far-band estimate in
the model gauge. In the §2.7 setting (model gauge, `C = {0} × [0,2R]`, `φ_d ∈ 𝒴_α([0,R])`,
`‖φ_d‖_𝒴 ≤ M`, `0 < a ≤ 2R`, `Δ(0,a)∖{(a,a)} ⊆ D` (common to (P-open) and (P-closed)), (K) on the
region `Δ(0,a) ∩ D`), for `0 < ε ≤ a/3`, `3ε < τ < a`, `B_far := [0,τ-3ε] × [τ-2ε,τ]` and
`ℓ ∈ {1,2}`: `top_ℓ(B_far) ≤ C_S^{(ℓ)}(ε,K)(1 + M + 𝒯_ℓ(τ-ε))`. The constants depend on
`(K,M,a,|Λ|,ε,α)` (L.670) and are fixed before `Λ, R, τ`, the data and the fields. -/
theorem ctxStrip (K M a L ε α : ℝ)
    (hK : 0 < K) (hM : 0 ≤ M) (ha : 0 < a) (hε : 0 < ε) (hεa : ε ≤ a/3)
    (hα0 : 1/2 < α) (hα1 : α < 1) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ (Λ R τ : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
      |Λ| = L → a ≤ 2*R → 3*ε < τ → τ < a →
      IsDevelopment 2 Λ R d D Ω2 r φ →
      YClass.MemY α R d → YClass.yNorm α R d ≤ M →
      centreTriangle 0 a \ {(a,a)} ⊆ D →
      LowerBounds K (lowerRegion a D) D Ω2 r φ →
      modelTopOne α (farBand ε τ) Ω2 r φ ≤
        ENNReal.ofReal C₁ * (1 + ENNReal.ofReal M + truncatedTopOne α (τ-ε) Ω2 r φ) ∧
      modelTopTwo α (farBand ε τ) Ω2 r φ ≤
        ENNReal.ofReal C₂ * (1 + ENNReal.ofReal M + truncatedTopTwo α (τ-ε) Ω2 r φ) := by
  obtain ⟨C₁, hC₁, h1⟩ := ctxStrip_levelOne K M a L ε α hK hM ha hε hεa hα0 hα1
  obtain ⟨C₂, hC₂, h2⟩ := ctxStrip_levelTwo K M a L ε α hK hM ha hε hεa hα0 hα1
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro Λ R τ d D Ω2 r φ hL haR hτε hτa hdev hd hNorm hfill hb
  exact ⟨h1 Λ R τ d D Ω2 r φ hL haR hτε hτa hdev hd hNorm hfill hb,
    h2 Λ R τ d D Ω2 r φ hL haR hτε hτa hdev hd hNorm hfill hb⟩

end CriticalCollapse.CtxGs187
