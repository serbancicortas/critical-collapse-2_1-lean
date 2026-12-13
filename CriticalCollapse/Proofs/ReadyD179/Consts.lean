module

public import CriticalCollapse.Proofs.GtCt14d.Contraction
public import CriticalCollapse.Proofs.GtCt14c.Norm
public import CriticalCollapse.Proofs.GtCt14.FixedPoint
public import CriticalCollapse.Proofs.ZClass.Defs
public import CriticalCollapse.Proofs.Flat.FLACm

/-!
# Source-defined constants and top-order seminorms of C3-X §1.2, §2.4, §2.5

Each definition cites the source lines.  Nothing here bundles a result.
-/

@[expose] public section
namespace CriticalCollapse.ReadyD179
open Set ZClass Flat CriticalCollapse.GtCt14
open scoped ENNReal

/-- `C_A := 20 + 9/(1-α)` (C3X-END). -/
noncomputable def cA (α : ℝ) : ℝ := 20 + 9 / (1 - α)

/-- `κ₂ := max(1, ‖F‖_{C²(J)})`. -/
noncomputable def kappa2 (t₀ δ : ℝ) (F : ℝ → ℝ) : ℝ := max 1 (fC2Norm t₀ δ F)

/-- `κ₃ := max(κ₂, ‖F‖_{C³(J)})`. -/
noncomputable def kappa3 (t₀ δ : ℝ) (F : ℝ → ℝ) : ℝ :=
  max (kappa2 t₀ δ F) (flatIntervalCmNorm t₀ δ 3 F).toReal

/-- `η_j := [F^{(j)}]_β` for the data on `J J` Hölder seminorm
of the `j`-th derivative, as a real number (`0` if it were infinite). -/
noncomputable def etaJ (t₀ δ α : ℝ) (j : ℕ) (F : ℝ → ℝ) : ℝ :=
  (holderSemi1 (α - 1 / 2) (Icc t₀ (t₀ + δ)) (iteratedDerivWithin j F (Icc t₀ (t₀ + δ)))).toReal

/-- `𝐌 := 4(1 + |Λ| + κ₂²)`. -/
noncomputable def bigM2 (Λ κ₂ : ℝ) : ℝ := 4 * (1 + |Λ| + κ₂ ^ 2)

/-- `L₂ := 𝐌 + 1`. -/
noncomputable def bigL2 (Λ κ₂ : ℝ) : ℝ := bigM2 Λ κ₂ + 1

/-- `𝔩₂ := 100 L₂²`. -/
noncomputable def smallL2 (Λ κ₂ : ℝ) : ℝ := 100 * bigL2 Λ κ₂ ^ 2

/-- `δ_{H2} := min(1, δ₁₄(𝐌), (2𝐌)^{-1/2}, (2200 𝔩₂⁴)^{-1/(1-β)})`, `β = α - 1/2`
(the ball hypotheses write `(2𝐌)^{-1/2}` as `(√(2𝐌))⁻¹`). -/
noncomputable def deltaH2 (Λ α κ₂ : ℝ) : ℝ :=
  min 1 (min (GtCt14.delta14 (bigM2 Λ κ₂)) (min (Real.sqrt (2 * bigM2 Λ κ₂))⁻¹
    ((2200 * smallL2 Λ κ₂ ^ 4) ^ (-(1 / (1 - (α - 1 / 2)))))))

/-- `Z₂* := 2(1+72κ₂) C_A η₂ + 156 κ₂² + 800 𝔩₂⁵`. -/
noncomputable def z2Star (Λ α κ₂ η₂ : ℝ) : ℝ :=
  2 * (1 + 72 * κ₂) * cA α * η₂ + 156 * κ₂ ^ 2 + 800 * smallL2 Λ κ₂ ^ 5

/-- `𝔩₃ := 10⁵ L₂⁵ (1 + Z₂*)`. -/
noncomputable def smallL3 (Λ α κ₂ η₂ : ℝ) : ℝ :=
  10 ^ 5 * bigL2 Λ κ₂ ^ 5 * (1 + z2Star Λ α κ₂ η₂)

/-- `δ_{3X} := min(δ_{H2}, (8600 𝔩₃⁵)^{-1/(1-β)})`. -/
noncomputable def delta3X (Λ α κ₂ η₂ : ℝ) : ℝ :=
  min (deltaH2 Λ α κ₂) ((8600 * smallL3 Λ α κ₂ η₂ ^ 5) ^ (-(1 / (1 - (α - 1 / 2)))))

/-- `⟨u⟩_j := max_{|γ|=j} ⟨∂^γ u⟩ Ω`: the supremum of the combined
seminorm `⟨·⟩` over the ordered coordinate words of length `j` (the convention;
within-`Ω` derivatives). -/
noncomputable def zTop (j : ℕ) (α : ℝ) (Ω : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ w : Fin j → Bool, zSemi α Ω (flatWordDerivative Ω (List.ofFn w) f)

/-- `Z₂(X) := ⟨r⟩₃ + ⟨ω⟩₂ + ⟨φ⟩₂`. -/
noncomputable def zTwo (α : ℝ) (Ω : Set (ℝ × ℝ)) (X : Triple) : ℝ≥0∞ :=
  zTop 3 α Ω X.1 + zTop 2 α Ω X.2.1 + zTop 2 α Ω X.2.2

/-- `Z₃(X) := ⟨r⟩₄ + ⟨ω⟩₃ + ⟨φ⟩₃`. -/
noncomputable def zThree (α : ℝ) (Ω : Set (ℝ × ℝ)) (X : Triple) : ℝ≥0∞ :=
  zTop 4 α Ω X.1 + zTop 3 α Ω X.2.1 + zTop 3 α Ω X.2.2

end CriticalCollapse.ReadyD179
