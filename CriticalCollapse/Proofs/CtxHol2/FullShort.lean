module

public import CriticalCollapse.Proofs.CtxHol2.LevelOne
public import CriticalCollapse.Proofs.CtxHol2.RadiusLevelTwo

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set

/-- Graph node CTX-HOL: the complete
level-two source Holder size is affine in the actual S_2 and E_2. All three
field contributions are assembled with one constant fixed before every field. -/
theorem ctxHol_levelTwoHolder (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ α u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ 1 → v₁-v₀ ≤ 1 →
    1/2 < α → α < 1 → ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
      interiorHolder 2 α Q Ω2 r φ ≤ ENNReal.ofReal C*
        (1+edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ+edgeTwo α u₀ u₁ v₀ v₁ Ω2 r φ) := by
  obtain ⟨Cp,hCp,hP⟩ := ctxHol_scalar_levelTwo r₀ k hr₀
  obtain ⟨Co,hCo,hO⟩ := ctxHol_omega_levelTwo r₀ k hr₀
  obtain ⟨Cr,hCr,hR⟩ := ctxHol_radius_levelTwo r₀ k hr₀
  refine ⟨Cp+Co+Cr,by positivity,?_⟩
  intro Λ α u₀ u₁ v₀ v₁ hu hv huLen hvLen hα0 hα1 Ω2 r φ
  dsimp only
  intro hsol hb
  have hp := hP Λ α α u₀ u₁ v₀ v₁ hu hv huLen hvLen (by linarith : 0 ≤ α) le_rfl hα1.le Ω2 r φ hsol hb
  have ho := hO Λ α u₀ u₁ v₀ v₁ hu hv huLen hvLen hα0 hα1 Ω2 r φ hsol hb
  have hr := hR Λ α u₀ u₁ v₀ v₁ hu hv huLen hvLen hα0 hα1 Ω2 r φ hsol hb
  have hh := add_le_add (add_le_add hp ho) hr
  change interiorHolder 2 α (Icc u₀ u₁ ×ˢ Icc v₀ v₁) Ω2 r φ ≤ _ at hh
  rw [← add_mul,← add_mul,← ENNReal.ofReal_add hCp.le hCo.le,
    ← ENNReal.ofReal_add (by positivity) hCr.le] at hh
  exact hh

/-- Graph node CTX-HOL: all three short-side
clauses with the exact source constant quantifier order. The one C_H2 controls
both the top-order sup and top-order Holder size. -/
theorem ctxHol_short (Λbar r₀ k : ℝ) (hr₀ : 0 < r₀) : Contract Λbar r₀ k := by
  obtain ⟨C₁,hC₁,hOne⟩ := ctxHol_levelOne r₀ k hr₀
  obtain ⟨Cs,hCs,hSup⟩ := ctxHol_levelTwoSup r₀ k hr₀
  obtain ⟨Ch,hCh,hHol⟩ := ctxHol_levelTwoHolder r₀ k hr₀
  refine ⟨C₁,Cs+Ch,hC₁.le,by positivity,?_⟩
  intro Λ _hΛ α hα0 hα1 u₀ v₀ a b ha ha1 hb hb1 Ω2 r φ
  dsimp only
  intro hsol hbase
  have hu : u₀ < u₀+a := by linarith
  have hv : v₀ < v₀+b := by linarith
  have huLen : u₀+a-u₀ ≤ 1 := by linarith
  have hvLen : v₀+b-v₀ ≤ 1 := by linarith
  refine ⟨hOne Λ α u₀ (u₀+a) v₀ (v₀+b) hu hv huLen hvLen hα0 hα1 Ω2 r φ hsol hbase,?_,?_⟩
  · exact (hSup Λ u₀ (u₀+a) v₀ (v₀+b) hu hv huLen hvLen Ω2 r φ hsol hbase).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith : Cs ≤ Cs+Ch)) (by positivity))
  · exact (hHol Λ α u₀ (u₀+a) v₀ (v₀+b) hu hv huLen hvLen hα0 hα1 Ω2 r φ hsol hbase).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith : Ch ≤ Cs+Ch)) (by positivity))

end CriticalCollapse.CtxHol
