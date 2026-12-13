module

public import CriticalCollapse.Proofs.Core239.Main
public import CriticalCollapse.Proofs.Rho254.Ext2

/-!
# GT-CT-MAIN#rho-extension, clauses (b)-(d): the core run on the extended datum

Source: §1.2(b)-(d) (L.72-L.92), proof §2.3 (L.208-L.247).
The core run (CORE-GEN) is the landed `Core239.gtCtCore`; the extended datum is `ext2 ρ φ_d`
(clause (a), `Ext2.lean`).  Constants: `v⁰(M,α,|Λ|) := (15/16) δ_*⁰((5/2)M)` and
`v_* := min(v⁰, 2ρ_*)`.

Proved here (route-neutral solve step, steps 1-3 and the reach of step 4):
the extended datum is admissible for CORE at `(ψ, L, M̂) = (E₂φ_d, 1, (5/2)M)` with no `ρ_*`
entry in the threshold, the radius is `K = C_A2 (45/2) M + 1`, the centre-normalised solution on
`Δ̄(0, δ_*⁰((5/2)M))` has cone radius reach `2ϱ(δ) ≥ v⁰`, and its cone data are `φ_d ∘ ϱ`
wherever `ϱ ≤ ρ_*`.  The model-gauge image and the restriction to `Δ(0,v_*)` (steps 4-5) are
not in this file.
-/

@[expose] public section
namespace CriticalCollapse.Rho254
open Set YClass GAb1 GtCt14 Loc4 Abel GtCore148 ReadyD179 Ctr220 Core239
open CentreExt SmallSet2.Unique

/-- `v⁰(M, α, |Λ|) := (15/16) δ_*⁰((5/2)M)` (node conclusion (c)). -/
noncomputable def v0 (Λ α M : ℝ) : ℝ := 15 / 16 * deltaStar Λ α (5 / 2 * M)

/-- `v_* := min(v⁰, 2ρ_*)` (node conclusion (c)). -/
noncomputable def vStar (Λ α M ρ : ℝ) : ℝ := min (v0 Λ α M) (2 * ρ)

/-- Graph node GT-CT-MAIN#rho-extension (b) (proof L.210-L.211): with
`L := 1` the domain condition `(17/32)δ ≤ L` holds for every `δ ≤ δ_*⁰((5/2)M)`, because
`δ_*⁰ ≤ 1`; no `ρ_*`-dependent threshold enters. -/
theorem gtCtMainRhoExtension_domain (Λ α M δ : ℝ) (hδ : δ ≤ deltaStar Λ α (5 / 2 * M)) :
    17 / 32 * δ ≤ 1 := by
  have h1 : deltaStar Λ α (5 / 2 * M) ≤ 1 := min_le_left _ _
  linarith

/-- Graph node GT-CT-MAIN#rho-extension (d): the CORE radius at
`M̂ = (5/2)M` is `K(M) = C_A2 C_Y M + 1` with `C_Y := 45/2 = 9 · (5/2)`. -/
theorem gtCtMainRhoExtension_radius (α M : ℝ) :
    Inv216.ballRadius α (5 / 2 * M) = Inv216.cA2 α * (45 / 2) * M + 1 := by
  unfold Inv216.ballRadius
  ring

/-- Graph node GT-CT-MAIN#rho-extension, clauses (b)-(d) up to the solve step
(proof §2.3 steps 1-3 and the reach bound of step 4):
with constants `v⁰ := (15/16)δ_*⁰((5/2)M) ∈ (0, 15/16]` chosen from `(M, α, |Λ|)` alone, for
every `0 < ρ_* ≤ 1` and `φ_d ∈ 𝒴_α([0,ρ_*])` with `‖φ_d‖_𝒴 ≤ M`: the extended datum
`ψ := E₂φ_d` lies in `𝒴_α([0,1])` with `‖ψ‖_𝒴 ≤ (5/2)M` and `ψ(0) = φ_d(0)`; the threshold
`δ := δ_*⁰((5/2)M)` is positive with `(17/32)δ ≤ 1`; the ball radius is `C_A2 (45/2) M + 1`;
`v_* := min(v⁰, 2ρ_*) ∈ (0, 2ρ_*]`; and CORE at `(ψ, 1, (5/2)M, δ)` yields a trace `F` in the
ball, a centre-normalised `𝒞²` RC solution `X` on `Δ̄(0,δ)` (class UJ, the frozen double-null
equations, both constraints, `m = 0` on `Γ`, `r > 0` off `Γ`), whose cone radius `ϱ` is `C³`,
vanishes at `0`, has `15/32 ≤ ϱ′ ≤ 17/32`, maps `[0,δ]` onto `[0,ϱ(δ)]` with reach
`2ϱ(δ) ≥ v⁰`, and whose cone data are `ψ ∘ ϱ`, hence `φ_d ∘ ϱ` wherever `ϱ ≤ ρ_*`. -/
theorem gtCtMainRhoExtension_coreRun (Λ α : ℝ) (hΛ : Λ < 0) (hα : 1 / 2 < α ∧ α < 1)
    (M : ℝ) (hM : 0 < M) :
    0 < v0 Λ α M ∧ v0 Λ α M ≤ 15 / 16 ∧
    ∀ (ρ : ℝ) (φ : ℝ → ℝ), 0 < ρ → ρ ≤ 1 → MemY α ρ φ → yNorm α ρ φ ≤ M →
      let ψ := ext2 ρ φ
      let δ := deltaStar Λ α (5 / 2 * M)
      let β := α - 1 / 2
      let K := Inv216.ballRadius α (5 / 2 * M)
      MemY α 1 ψ ∧ yNorm α 1 ψ ≤ 5 / 2 * M ∧ ψ 0 = φ 0 ∧
      0 < δ ∧ 17 / 32 * δ ≤ 1 ∧
      K = Inv216.cA2 α * (45 / 2) * M + 1 ∧
      0 < vStar Λ α M ρ ∧ vStar Λ α M ρ ≤ 2 * ρ ∧ vStar Λ α M ρ ≤ v0 Λ α M ∧
      ∃ (F : ℝ → ℝ) (X : Triple), F ∈ traceBall β δ K (φ 0) ∧ X ∈ classUJ Λ F 0 δ ∧
        ContDiffOn ℝ 3 (centreConeRadius X) (Icc 0 δ) ∧
        centreConeRadius X 0 = 0 ∧
        (∀ v ∈ Icc 0 δ, 15 / 32 ≤ derivWithin (centreConeRadius X) (Icc 0 δ) v ∧
          derivWithin (centreConeRadius X) (Icc 0 δ) v ≤ 17 / 32) ∧
        centreConeRadius X '' Icc 0 δ = Icc 0 (centreConeRadius X δ) ∧
        centreConeRadius X '' Icc 0 δ ⊆ Icc 0 (17 / 32 * δ) ∧
        v0 Λ α M ≤ 2 * centreConeRadius X δ ∧
        (∀ v ∈ Icc 0 δ, X.2.2 (v / 2, v / 2) = ψ (centreConeRadius X v)) ∧
        (∀ v ∈ Icc 0 δ, centreConeRadius X v ≤ ρ →
          X.2.2 (v / 2, v / 2) = φ (centreConeRadius X v)) ∧
        IsDoubleNullSolution 2 Λ (centreTriangle 0 δ)
          (fun q => Real.exp (toNullField X.2.1 q)) (toNullField X.1) (toNullField X.2.2) ∧
        (∀ p ∈ centreTriangle 0 δ,
          GT03.constraintU (centreTriangle 0 δ)
            (fun q => Real.exp (toNullField X.2.1 q)) (toNullField X.1) (toNullField X.2.2) p = 0 ∧
          GT03.constraintV (centreTriangle 0 δ)
            (fun q => Real.exp (toNullField X.2.1 q)) (toNullField X.1) (toNullField X.2.2) p = 0) ∧
        (∀ t ∈ Icc 0 δ, hawkingMass Λ (centreTriangle 0 δ)
          (fun q => Real.exp (toNullField X.2.1 q)) (toNullField X.1) (t, t) = 0) ∧
        (∀ p ∈ centreTriangle 0 δ, p.1 < p.2 → 0 < toNullField X.1 p) := by
  have hM' : 0 < 5 / 2 * M := by linarith
  have hδ : 0 < deltaStar Λ α (5 / 2 * M) := deltaStar_pos hα hM'
  have hδ1 : deltaStar Λ α (5 / 2 * M) ≤ 1 := min_le_left _ _
  refine ⟨by unfold v0; positivity, by unfold v0; linarith, ?_⟩
  intro ρ φ hρ hρ1 hφ hφM
  dsimp only
  obtain ⟨hψ, hψeq, -, -, hψN⟩ := gtCtMainRhoExtension_ext2 (by linarith [hα.1]) hρ hρ1 hφ
  have hψM : yNorm α 1 (ext2 ρ φ) ≤ 5 / 2 * M := hψN.trans (by linarith)
  have hψ0 : ext2 ρ φ 0 = φ 0 := ext2_zero hρ hφ.1
  have hdom : 17 / 32 * deltaStar Λ α (5 / 2 * M) ≤ 1 :=
    gtCtMainRhoExtension_domain Λ α M _ le_rfl
  have hv0 : 0 < v0 Λ α M := by unfold v0; positivity
  refine ⟨hψ, hψM, hψ0, hδ, hdom, gtCtMainRhoExtension_radius α M,
    lt_min hv0 (by linarith), min_le_right _ _, min_le_left _ _, ?_⟩
  have core := (gtCtCore Λ α hΛ hα (5 / 2 * M) hM').2 1 (ext2 ρ φ) (deltaStar Λ α (5 / 2 * M))
    one_pos le_rfl hψ hψM hδ le_rfl hdom
  dsimp only at core
  obtain ⟨-, Sigma, hA0, -, -, F, -, hcone, hsol, hRC, hmass, hpos, -⟩ := core
  obtain ⟨hUJ, hC, h0, h1, -, -, himg, hsub, -⟩ := hA0 F
  refine ⟨F.1, Sigma F, by simpa only [hψ0] using F.2, hUJ, hC, h0, h1, himg, hsub, ?_, hcone,
    ?_, hsol, hRC, hmass, hpos⟩
  · -- reach: `15/32 · δ ≤ ϱ(δ) − ϱ(0)` by the lower mean value bound
    have hmv := mul_sub_le_sub_of_le_deriv (ℓ := deltaStar Λ α (5 / 2 * M)) (m := 15 / 32)
      (a := 0) (b := deltaStar Λ α (5 / 2 * M)) (hC.differentiableOn (by norm_num))
      (fun t ht => (h1 t ht).1) le_rfl hδ.le le_rfl
    rw [h0] at hmv
    unfold v0
    linarith
  · intro v hv hvρ
    rw [hcone v hv]
    have hmem : centreConeRadius (Sigma F) v ∈ Icc 0 (17 / 32 * deltaStar Λ α (5 / 2 * M)) :=
      hsub (mem_image_of_mem _ hv)
    exact hψeq ⟨hmem.1, hvρ⟩

end CriticalCollapse.Rho254
