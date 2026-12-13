module

public import CriticalCollapse.Proofs.SmallSet2.Uniqueness

/-!
# GT-CT-14, uniqueness clause (step 8 L.372–380)

The solution class of the GT-CT-14 conclusion is the `Loc4.classUJ Λ F t₀ δ`:
`(r, ω, φ) ∈ C³ × C² × C²(Δ_J)` (within-`Δ_J` derivatives), solving (ρt 1)–(ρt 3)
(arXiv v1 L.895–897; (ρt 1) on `Δ_J ∖ Γ` where it is defined, with `r > 0` there) with the centre
data `r = 0, ∂_ρ r = 1, ω = ∂_ρ ω = 0, φ = F, ∂_ρ φ = 0` on `Γ` (arXiv v1 L.900–902).
-/

@[expose] public section

namespace CriticalCollapse.GtCt14

open Set Loc4

/-- Graph node GT-CT-14 (uniqueness part; proof step 8,
L.372–380, proved in `SmallSet2.Unique.gtCt14Uniqueness`): two `C³ × C² × C²(Δ_J)` solutions of
(ρt 1)–(ρt 3) with the same centre data coincide on the whole closed triangle `Δ_J`. It holds for
every `δ > 0`, in particular for every `δ ≤ δ₁₄(𝐌)`. -/
theorem gtCt14_uniqueness {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ F t₀ δ) :
    EqOn X.1 Y.1 (deltaJ t₀ δ) ∧ EqOn X.2.1 Y.2.1 (deltaJ t₀ δ) ∧
      EqOn X.2.2 Y.2.2 (deltaJ t₀ δ) := by
  have h := SmallSet2.Unique.gtCt14Uniqueness hδ hX hY
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · exact congrArg Prod.fst (h hp)
  · exact congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) (h hp)
  · exact congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) (h hp)

/-- Graph node GT-CT-14 ("unique"): the solution class has at
most one element, as a statement about `Set.Subsingleton` after restriction to `Δ_J`. -/
theorem gtCt14_restrict_subsingleton {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) :
    ((fun X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) =>
      fun p : deltaJ t₀ δ => (X.1 p, X.2.1 p, X.2.2 p)) '' classUJ Λ F t₀ δ).Subsingleton := by
  rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
  funext p
  obtain ⟨h1, h2, h3⟩ := gtCt14_uniqueness hδ hX hY
  simp only [h1 p.2, h2 p.2, h3 p.2]

end CriticalCollapse.GtCt14
