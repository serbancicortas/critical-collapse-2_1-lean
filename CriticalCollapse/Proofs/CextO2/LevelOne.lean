module

public import CriticalCollapse.Proofs.CextO2.Iteration
public import CriticalCollapse.Proofs.CextO2.FarGeometry

@[expose] public section

namespace CriticalCollapse.CextO2

open Set CentreExt
open scoped ENNReal

/-- The source truncated level-one size T1(tau),
, with the landed rho-t topOne carrier. -/
noncomputable def truncatedTopOne (α τ : ℝ) (Ω r φ : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  topOne α (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT (fun p => Real.log (Ω p)))
    (pullbackRhoT r) (pullbackRhoT φ)

/-- Graph node GT-CT-PERS-L#level1-finite, instantiated for persistence
: every actual truncated topOne is finite from the
source development alone; no J-argument or higher regularity is needed. -/
theorem ctxPers_levelOne_finite {Λ R a α : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D) (hα0 : 1/2 < α) (hα1 : α < 1) :
    ∀ τ ∈ Ioo 0 a, truncatedTopOne α τ Ω r φ < ⊤ := by
  intro τ hτ
  exact gtCtPersL_level1Finite_of_solution hα0 hα1 hτ
    (fun _ hp => (truncatedTriangle_subset_lowerRegion hdev hfill hτ.2 hp).2.2.2)
    hdev.2.2.2.2.2.1

/-- Graph node GT-CT-PERS-L, level-one assembly
: the source vertex base and one-step bounds
imply the uniform level-one estimate. Landed classical finiteness discharges
the whole finiteness condition before level two, with no J input. -/
theorem ctxPers_levelOne_of_iteration_inputs
    (a α ε A B b : ℝ) (hα0 : 1/2 < α) (hα1 : α < 1)
    (hε : 0 < ε) (hA : 1 ≤ A) (hB : 0 ≤ B) (hb : 0 ≤ b)
    {Λ R : ℝ} {d : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hbase : ∀ τ ∈ Ioo 0 a, τ ≤ 3*ε → truncatedTopOne α τ Ω r φ ≤ ENNReal.ofReal b)
    (hstep : ∀ τ ∈ Ioo 0 a, 3*ε < τ →
      truncatedTopOne α τ Ω r φ ≤ ENNReal.ofReal B+ENNReal.ofReal A*truncatedTopOne α (τ-ε) Ω r φ) :
    ∀ τ ∈ Ioo 0 a, truncatedTopOne α τ Ω r φ ≤
      ENNReal.ofReal (restartBound A B b (Nat.ceil (a/ε))) := by
  have hfin := ctxPers_levelOne_finite hdev hfill hα0 hα1
  exact fun τ hτ => gtCtPersL_fixedStep_bound hε hA hB hb
    (fun s hs _ _ _ _ => hfin s hs) hbase (fun t ht hlarge _ => hstep t ht hlarge) τ hτ (hfin τ hτ)

end CriticalCollapse.CextO2
