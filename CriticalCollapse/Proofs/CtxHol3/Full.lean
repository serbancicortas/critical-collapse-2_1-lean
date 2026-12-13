module

public import CriticalCollapse.Proofs.CtxHol3.LongOne
public import CriticalCollapse.Proofs.CtxHol3.Assembly

@[expose] public section

namespace CriticalCollapse.CtxHol.Long

open Set

/-- Graph node CTX-HOL: the complete
level-two source Holder size is affine in the actual S_2 and E_2. All three
field contributions are assembled with one constant fixed before every field. -/
theorem ctxHol_levelTwoHolder (r₀ k : ℝ) (hr₀ : 0 < r₀) (ell : ℝ) (hell : 1 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ α u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ ell → v₁-v₀ ≤ ell →
    1/2 < α → α < 1 → ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
      interiorHolder 2 α Q Ω2 r φ ≤ ENNReal.ofReal C*
        (1+edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ+edgeTwo α u₀ u₁ v₀ v₁ Ω2 r φ) := by
  obtain ⟨Cp,hCp,hP⟩ := ctxHol_scalar_levelTwo r₀ k hr₀ ell hell
  obtain ⟨Co,hCo,hO⟩ := ctxHol_omega_levelTwo r₀ k hr₀ ell hell
  obtain ⟨Cr,hCr,hR⟩ := ctxHol_radius_levelTwo r₀ k hr₀ ell hell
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

end CriticalCollapse.CtxHol.Long

namespace CriticalCollapse.CtxHol

open Set

/-- Graph node CTX-HOL: all three clauses on arbitrary
rectangles with a prior bound on the sum of the side lengths. Both constants
precede alpha, the rectangle, the fields and the actual edge sizes. -/
theorem ctxHol_long (Λbar r₀ k ell : ℝ) (hr₀ : 0 < r₀) (hell : 0 ≤ ell) :
    LongContract Λbar r₀ k ell := by
  let L := max 1 ell
  have hL : 1 ≤ L := le_max_left _ _
  have hellL : ell ≤ L := le_max_right _ _
  obtain ⟨C₁,hC₁,hOne⟩ := LongOne.ctxHol_levelOne r₀ k hr₀ L hL
  obtain ⟨Cs,hCs,hSup⟩ := ctxHol_levelTwoSup_length r₀ k hr₀ ell hell
  obtain ⟨Ch,hCh,hHol⟩ := Long.ctxHol_levelTwoHolder r₀ k hr₀ L hL
  refine ⟨C₁,Cs+Ch,hC₁.le,by positivity,?_⟩
  intro Λ _hΛ α hα0 hα1 u₀ v₀ a b ha hb hab Ω2 r φ
  dsimp only
  intro hsol hbase
  have hu : u₀ < u₀+a := by linarith
  have hv : v₀ < v₀+b := by linarith
  have huLen : u₀+a-u₀ ≤ ell := by linarith
  have hvLen : v₀+b-v₀ ≤ ell := by linarith
  refine ⟨hOne Λ α u₀ (u₀+a) v₀ (v₀+b) hu hv (huLen.trans hellL)
    (hvLen.trans hellL) hα0 hα1 Ω2 r φ hsol hbase,?_,?_⟩
  · exact (hSup Λ u₀ (u₀+a) v₀ (v₀+b) hu hv huLen hvLen Ω2 r φ hsol hbase).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith : Cs ≤ Cs+Ch)) (by positivity))
  · exact (hHol Λ α u₀ (u₀+a) v₀ (v₀+b) hu hv (huLen.trans hellL)
      (hvLen.trans hellL) hα0 hα1 Ω2 r φ hsol hbase).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith : Ch ≤ Cs+Ch)) (by positivity))

/-- Graph node CTX-HOL: the complete short- and long-side
Hölder propagation theorem, at the exact node regularity and constant scope. -/
theorem ctxHol (Λbar r₀ k : ℝ) (hr₀ : 0 < r₀) :
    Contract Λbar r₀ k ∧ ∀ ell : ℝ, 0 ≤ ell → LongContract Λbar r₀ k ell :=
  ⟨ctxHol_short Λbar r₀ k hr₀, fun ell hell => ctxHol_long Λbar r₀ k ell hr₀ hell⟩

end CriticalCollapse.CtxHol
