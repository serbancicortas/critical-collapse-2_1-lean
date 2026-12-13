module

public import CriticalCollapse.Proofs.Locex173.PicardLimit

/-!
The proof of LOCEX-EX (L.149-L.166, proof §2.4 L.337-L.355) combines LOC4-RAD
(`LocBnc149.loc4Rad`), GT-CT-14 invariance and contraction (`GtCt14d`), the explicit start
triple (`GtCt14c.startTriple_mem`) and constructive Banach/Picard convergence
(`Locex173.picard_iterates_tendsto`).
-/

@[expose] public section

namespace CriticalCollapse.Locex173

open Set Filter Topology Abel Loc4 Loc4b CentreExt SmallSet2.Unique CriticalCollapse.GtCt14
open LocBnc149

/-- One step of the GT-CT-14 map keeps the ball `𝔅(M̄)` at an admissible radius
(GT-CT-14 steps 3-4). -/
theorem gtCt14Map_mem_ball {Λ t₀ δ Mbar : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)))
    (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ Mbar)
    (hδ14 : δ ≤ delta14 Mbar) {X : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F Mbar) :
    gtCt14Map Λ t₀ δ F X ∈ gtCt14Ball Λ t₀ δ F Mbar := by
  have hM4 : 4 ≤ Mbar := by nlinarith [abs_nonneg Λ, sq_nonneg (fC2Norm t₀ δ F)]
  obtain ⟨-, hδM, hδS, -⟩ := delta14_properties hM4 hδ14
  obtain ⟨-, -, -, hMδ⟩ := ball_small_parameters (F := F) (Λ := Λ) (t₀ := t₀) hδ hδM hM
  exact ⟨(gtCt14Map_ballGamma hδ hF hMδ hX).1, (gtCt14Map_ballGamma hδ hF hMδ hX).2,
    gtCt14Map_invariant hδ hδM hδS hF hM hX⟩

/-- Graph node LOCEX-EX (proof L.337-L.355): let `Λ < 0`,
`J = [t₀, t₀+δ]`, `M̄ ≥ 4(1+|Λ|+‖F‖²_{C²(J)})` and `δ ≤ min(1, δ₁₄(M̄))`. There is a solution
map `Σ` such that for every datum `f ∈ C²(J)` admissible at the same `M̄`:
(i) the GT-CT-14 map `Φ` sends `𝔅(M̄)` into itself and is a contraction with factor `1/2` for
the `C³ × C² × C²` distance; the explicit triple `X⁽⁰⁾ = (ρ+|Λ|ρ³/3, D[(∂_t A[f])²+2|Λ|], A[f])`
lies in `𝔅(M̄)`; `Σ(f) ∈ 𝔅(M̄)` is a fixed point of `Φ`, every fixed point of `Φ` in `𝔅(M̄)`
equals `Σ(f)` on `Δ_J`, and for every `X⁽⁰⁾ ∈ 𝔅(M̄)` the Picard iterates `Φⁿ X⁽⁰⁾` converge to
`Σ(f)` in `C³ × C² × C²(Δ_J)`;
(ii) `Σ(f)` lies in the class `𝒰_J` (it solves (ρt1)-(ρt3) with the centre data), is the
unique solution in that class, satisfies both Raychaudhuri constraints, `m = 0` on `Γ`, `r > 0`
off `Γ` and `r ≥ ρ/2`;
(iii) `Σ` is Lipschitz in the datum with the constant `C₂(M̄) > 0`. -/
theorem locexEx {Λ t₀ δ Mbar : ℝ} {F : ℝ → ℝ} (hΛ : Λ < 0) (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)))
    (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ Mbar)
    (hδsel : δ ≤ min 1 (delta14 Mbar)) :
    ∃ solutionMap : (ℝ → ℝ) → Triple,
      (∀ f : ℝ → ℝ, ContDiffOn ℝ 2 f (Icc t₀ (t₀ + δ)) →
        4 * (1 + |Λ| + fC2Norm t₀ δ f ^ 2) ≤ Mbar →
        ((∀ X ∈ gtCt14Ball Λ t₀ δ f Mbar, gtCt14Map Λ t₀ δ f X ∈ gtCt14Ball Λ t₀ δ f Mbar) ∧
          (∀ X ∈ gtCt14Ball Λ t₀ δ f Mbar, ∀ Y ∈ gtCt14Ball Λ t₀ δ f Mbar, ∀ ε : ℝ,
            TripleDist (deltaJ t₀ δ) X Y ε →
            TripleDist (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ f X) (gtCt14Map Λ t₀ δ f Y) (ε / 2)) ∧
          startTriple Λ t₀ δ f ∈ gtCt14Ball Λ t₀ δ f Mbar ∧
          solutionMap f ∈ gtCt14Ball Λ t₀ δ f Mbar ∧
          (EqOn (solutionMap f).1 (gtCt14Map Λ t₀ δ f (solutionMap f)).1 (deltaJ t₀ δ) ∧
            EqOn (solutionMap f).2.1 (gtCt14Map Λ t₀ δ f (solutionMap f)).2.1 (deltaJ t₀ δ) ∧
            EqOn (solutionMap f).2.2 (gtCt14Map Λ t₀ δ f (solutionMap f)).2.2 (deltaJ t₀ δ)) ∧
          (∀ Y ∈ gtCt14Ball Λ t₀ δ f Mbar,
            (EqOn Y.1 (gtCt14Map Λ t₀ δ f Y).1 (deltaJ t₀ δ) ∧
              EqOn Y.2.1 (gtCt14Map Λ t₀ δ f Y).2.1 (deltaJ t₀ δ) ∧
              EqOn Y.2.2 (gtCt14Map Λ t₀ δ f Y).2.2 (deltaJ t₀ δ)) →
            EqOn Y.1 (solutionMap f).1 (deltaJ t₀ δ) ∧
              EqOn Y.2.1 (solutionMap f).2.1 (deltaJ t₀ δ) ∧
              EqOn Y.2.2 (solutionMap f).2.2 (deltaJ t₀ δ)) ∧
          (∀ X₀ ∈ gtCt14Ball Λ t₀ δ f Mbar,
            TripleJetLimit (deltaJ t₀ δ) (fun n => (gtCt14Map Λ t₀ δ f)^[n] X₀)
              (solutionMap f))) ∧
        (solutionMap f ∈ classUJ Λ f t₀ δ ∧
          (∀ Y ∈ classUJ Λ f t₀ δ,
            EqOn Y.1 (solutionMap f).1 (deltaJ t₀ δ) ∧
            EqOn Y.2.1 (solutionMap f).2.1 (deltaJ t₀ δ) ∧
            EqOn Y.2.2 (solutionMap f).2.2 (deltaJ t₀ δ)) ∧
          (∀ p ∈ centreTriangle t₀ (t₀ + δ),
              GT03.constraintU (centreTriangle t₀ (t₀ + δ))
                (fun q => Real.exp (toNullField (solutionMap f).2.1 q))
                (toNullField (solutionMap f).1) (toNullField (solutionMap f).2.2) p = 0 ∧
              GT03.constraintV (centreTriangle t₀ (t₀ + δ))
                (fun q => Real.exp (toNullField (solutionMap f).2.1 q))
                (toNullField (solutionMap f).1) (toNullField (solutionMap f).2.2) p = 0) ∧
          (∀ t ∈ Icc t₀ (t₀ + δ),
              hawkingMass Λ (centreTriangle t₀ (t₀ + δ))
                (fun q => Real.exp (toNullField (solutionMap f).2.1 q))
                (toNullField (solutionMap f).1) (t, t) = 0) ∧
          (∀ p ∈ centreTriangle t₀ (t₀ + δ), p.1 < p.2 →
              0 < toNullField (solutionMap f).1 p) ∧
          (∀ p ∈ deltaJ t₀ δ, p.1 / 2 ≤ (solutionMap f).1 p))) ∧
      0 < lipschitz14Constant Mbar ∧
      (∀ f g : ℝ → ℝ, ContDiffOn ℝ 2 f (Icc t₀ (t₀ + δ)) →
        ContDiffOn ℝ 2 g (Icc t₀ (t₀ + δ)) →
        4 * (1 + |Λ| + fC2Norm t₀ δ f ^ 2) ≤ Mbar →
        4 * (1 + |Λ| + fC2Norm t₀ δ g ^ 2) ≤ Mbar →
        topTripleDistance (deltaJ t₀ δ) (solutionMap f) (solutionMap g) ≤
          lipschitz14Constant Mbar * fC2Norm t₀ δ (fun t => f t - g t)) := by
  have hδ14 : δ ≤ delta14 Mbar := hδsel.trans (min_le_right _ _)
  obtain ⟨-, hLpos, hmaps⟩ := loc4Rad hΛ hδ hF hM
  obtain ⟨solutionMap, hsol, hlip⟩ := hmaps t₀ δ hδ hδ14
  refine ⟨solutionMap, fun f hf hfM => ?_, hLpos, hlip⟩
  obtain ⟨hball, hfix, hclass, huniq, hcons, hhalf⟩ := hsol f hf hfM
  have hu : UniqueDiffOn ℝ (deltaJ t₀ δ) := uniqueDiffOn_deltaJ t₀ hδ
  have hmapsB : ∀ X ∈ gtCt14Ball Λ t₀ δ f Mbar,
      gtCt14Map Λ t₀ δ f X ∈ gtCt14Ball Λ t₀ δ f Mbar :=
    fun X hX => gtCt14Map_mem_ball hδ hf hfM hδ14 hX
  have hcontr : ∀ X ∈ gtCt14Ball Λ t₀ δ f Mbar, ∀ Y ∈ gtCt14Ball Λ t₀ δ f Mbar, ∀ ε : ℝ,
      TripleDist (deltaJ t₀ δ) X Y ε →
      TripleDist (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ f X) (gtCt14Map Λ t₀ δ f Y) (ε / 2) :=
    fun X hX Y hY ε h =>
      LocexW168.locExEX_selectedRadiusContraction hΛ hδ hf hfM hδ14 hX hY h
  have hpic := picard_iterates_tendsto (isCompact_deltaJ t₀ δ) hu
    (gtCt14Ball Λ t₀ δ f Mbar) (gtCt14Map Λ t₀ δ f) (fun X hX => hX.1) hmapsB hcontr
    hball hfix
  exact ⟨⟨hmapsB, hcontr, LocexW168.locExEX_selectedRadiusStart hδ hf hfM hδ14, hball, hfix,
    hpic.2, hpic.1⟩, hclass, huniq, hcons.1, hcons.2.1, hcons.2.2, hhalf⟩

end CriticalCollapse.Locex173
