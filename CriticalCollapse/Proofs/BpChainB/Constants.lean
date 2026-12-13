module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section
namespace CriticalCollapse.BpChainB

/--: the source coefficient M₁. -/
noncomputable def M1 (L : ℝ) : ℝ := 2000 * L ^ (3 / 2 : ℝ)

/--: the source coefficient K₄₁. -/
noncomputable def K41 (L U A : ℝ) : ℝ :=
  Real.sqrt (2 * A) * L ^ (3 / 2 : ℝ) * (3200 / U + 263 * U + 6600)

/--: the source coefficient K₄₂. -/
def K42 (L U : ℝ) : ℝ := L * (15 + 36 * U)

/--: the source coefficient K₅. -/
noncomputable def K5 (L U A : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((1001 / 1000 : ℝ) *
    (1 + 160000 * Real.sqrt L * A * U * (max 1 U) ^ (1 / 20 : ℝ)) +
    200 * Real.sqrt L * (2 * A) ^ (3 / 2 : ℝ) * U * K41 L U A +
    800 * Real.sqrt L * A ^ 2 * U * (max 1 U) ^ (1 / 20 : ℝ) * K42 L U + 10)

/--: the source constant C_b in (4.9).
Its only dependence on p is through log⁺ U + p. -/
noncomputable def Cb (p : ℕ) (L U A : ℝ) : ℝ :=
  3 * (K5 L U A ^ 2 / (7 * U ^ 2) +
    185000000000 * L ^ 2 * A ^ 2 * U ^ (-2 : ℝ) * (max 0 (Real.log U) + p) +
    7600000 * L * A ^ 2 * (max 1 U) ^ (1 / 10 : ℝ) +
    21000000000000000 * L ^ 3 * A ^ 3 * U⁻¹ +
    820000000000 * L ^ 2 * A ^ 3 * U * (max 1 U) ^ (1 / 10 : ℝ) +
    730000000000000 * L ^ 2 * A ^ 2 +
    1640000000000 * L * A ^ 2 * (max 1 U) ^ (1 / 10 : ℝ))

/-- Graph node BP-PERT-b (4.9): positivity of the explicit source constant. -/
theorem cb_pos (p : ℕ) {L U A : ℝ} (hL : 0 < L) (hU : 0 < U) (hA : 0 < A) :
    0 < Cb p L U A := by
  unfold Cb
  have : 0 ≤ max 0 (Real.log U) := le_max_left _ _
  positivity

/--: ν₁, sufficient for S1. -/
noncomputable def nu1 (p : ℕ) (L U : ℝ) : ℝ :=
  min ((80000 * L) ^ (-4 / 3 : ℝ)) ((2 * U ^ (1 / (5 * p) : ℝ)) ^ (-4 : ℝ))

/--: ν₃, sufficient for S3. -/
noncomputable def nu3 (U A : ℝ) : ℝ := (200 * A * U) ^ (-4 : ℝ)

/--: ν₅, sufficient for S5. -/
noncomputable def nu5 (p : ℕ) (L U : ℝ) : ℝ :=
  min ((4000 * U ^ (1 / (5 * p) : ℝ)) ^ (-6 : ℝ))
    ((2000000 * L) ^ (-3 / 2 : ℝ))

/--: ν₆, sufficient for S6. -/
noncomputable def nu6 (p : ℕ) (L U A : ℝ) : ℝ :=
  min ((40 * L * A * U) ^ (-4 / 3 : ℝ))
    ((64 * A) ^ (-(60 * p) / (5 * p - 6) : ℝ))

/--: ν₇, where C = exp(2) C_b. -/
noncomputable def nu7 (p : ℕ) (L U A : ℝ) : ℝ :=
  (Real.exp 2 * Cb p L U A) ^ (-6 : ℝ)

/--: ν₈, sufficient for S8. -/
noncomputable def nu8 (L U A : ℝ) : ℝ := (330000 * L * A * U)⁻¹

/--: ν₉, sufficient for S9. -/
noncomputable def nu9 (L A : ℝ) : ℝ := (26000000 * L * A) ^ (-20 / 19 : ℝ)

/--, (5.3): the explicit, λ-free source cutoff. -/
noncomputable def v0Prime (p : ℕ) (L U A v0 : ℝ) : ℝ :=
  min v0 (min (nu1 p L U) (min (nu3 U A) (min (nu5 p L U)
    (min (nu6 p L U A) (min (nu7 p L U A) (min (nu8 L U A) (nu9 L A)))))))

/-- Graph node BP-PERT#smallness-S1-S7 (5.3): the source cutoff is positive. -/
theorem v0Prime_pos (p : ℕ) {L U A v0 : ℝ}
    (hL : 0 < L) (hU : 0 < U) (hA : 0 < A) (hv0 : 0 < v0) :
    0 < v0Prime p L U A v0 := by
  have hCb := cb_pos p hL hU hA
  unfold v0Prime nu1 nu3 nu5 nu6 nu7 nu8 nu9
  positivity

/--: the source ε₅ of BP-BG. -/
noncomputable def backgroundEps5 (L A : ℝ) : ℝ :=
  min 1 (Real.log 2 / (32000000 * L * A))

/--: the source v₀ of BP-BG. -/
noncomputable def backgroundV0 (L U A v1 vGamma : ℝ) : ℝ :=
  min 1 (min v1 (min (U / 2000) (min (1 / (40000 * L * A * U)) vGamma)))

end CriticalCollapse.BpChainB
